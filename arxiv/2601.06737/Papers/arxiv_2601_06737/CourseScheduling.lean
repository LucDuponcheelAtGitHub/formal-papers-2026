module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Sinhal, Arpana Sinhal, Amit Sinhal,
   Amit Hirawat, "Algorithmic Reductions: Network Flow and NP-Completeness in Real-World
   Scheduling Problems", arXiv:2601.06737, https://arxiv.org/abs/2601.06737. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ChromaticNumber
import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Course Scheduling as an NP-Complete Problem

Formalizes Sections 3.1–3.3 (`main.tex:269-336`) of Anay Sinhal,
Arpana Sinhal, Amit Sinhal, and Amit Hirawat, *"Algorithmic Reductions: Network Flow and
NP-Completeness in Real-World Scheduling Problems"* (`arXiv:2601.06737`):

- **Definition 2** (`main.tex:280-290`): abstract `CourseConflict C`, `IsValidSchedule`,
  `IsValidSlotAssignment` (literal `{1, ..., k}` slot indexing), `CanSchedule`, `CanScheduleLe`,
  and `minTimeSlots`, together with the exact correspondence with `SimpleGraph.Colorable` and
  `SimpleGraph.chromaticNumber` (`main.tex:292`).
- **Decision Language & Polynomial-Time Verifier** (`main.tex:303-309`): `CourseSchedulingInstance`,
  its binary encoding `encCourseScheduling`, the decision language `CourseScheduling`, the
  polynomial-time schedule verifier `courseSchedulingCheck`, and `courseScheduling_mem_NP`
  (`CourseScheduling ∈ NP encCourseScheduling`).
- **Claim 1 & Polynomial-Time Reduction** (`main.tex:311-335`): `graphColoringToCSP`, its
  correctness equivalence `graphColoringToCSP_mem_iff` (`G` is `k`-colorable iff `C` can be
  scheduled in `≤ k` time slots), `computableInPolyTime_graphColoringToCSP`, and
  `polyTimeReducible_chromaticNumber_courseScheduling`.
- **Theorem 2** (`main.tex:296-298`): `courseScheduling_npComplete`
  (`Cslib.Complexity.NPComplete encCourseScheduling CourseScheduling`), together with the
  `P = NP` consequence (`main.tex:340`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building on the Cook–Levin and Graph Coloring NP-completeness theorems in
`CslibFrontier`.
-/

public section

namespace Papers.arxiv_2601_06737

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Definition 2: Abstract Course Scheduling Problem -/

section AbstractCSP

/-- An abstract instance `(C, Conflict)` of the **Course Scheduling Problem (CSP)** (Definition 2,
`main.tex:280-290`): a course set `C` equipped with a binary conflict relation
`conflict ⊆ C × C`. -/
@[ext]
structure CourseConflict (C : Type*) where
  /-- Conflict relation `Conflict ⊆ C × C`: `(c₁, c₂) ∈ conflict` holds when courses `c₁` and `c₂`
  share enrolled students and cannot be scheduled in the same time slot. -/
  conflict : Set (C × C)

variable {C : Type*}

/-- A `k`-slot schedule `σ : C → Fin k` is valid if conflicting courses receive distinct time
slots (Definition 2, Eq. (5), `main.tex:286-289`). -/
def CourseConflict.IsValidSchedule (inst : CourseConflict C) (k : ℕ) (σ : C → Fin k) : Prop :=
  ∀ c₁ c₂ : C, (c₁, c₂) ∈ inst.conflict → σ c₁ ≠ σ c₂

/-- Literal 1-indexed `{1, 2, ..., k}` slot assignment formulation of Definition 2
(`main.tex:286-289`). -/
def CourseConflict.IsValidSlotAssignment (inst : CourseConflict C) (k : ℕ) (σ : C → ℕ) : Prop :=
  (∀ c : C, 1 ≤ σ c ∧ σ c ≤ k) ∧ ∀ c₁ c₂ : C, (c₁, c₂) ∈ inst.conflict → σ c₁ ≠ σ c₂

/-- `inst` can be scheduled using `k` time slots. -/
def CourseConflict.CanSchedule (inst : CourseConflict C) (k : ℕ) : Prop :=
  ∃ σ : C → Fin k, inst.IsValidSchedule k σ

/-- `inst` can be scheduled using at most `k` time slots (`main.tex:320`, `main.tex:325`). -/
def CourseConflict.CanScheduleLe (inst : CourseConflict C) (k : ℕ) : Prop :=
  ∃ m ≤ k, inst.CanSchedule m

/-- Existence of a `Fin k`-valued valid schedule is equivalent to existence of a `{1, ..., k}`
valid slot assignment. -/
theorem CourseConflict.canSchedule_iff_exists_slotAssignment (inst : CourseConflict C) (k : ℕ) :
    inst.CanSchedule k ↔ ∃ σ : C → ℕ, inst.IsValidSlotAssignment k σ := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun c => (σ c).val + 1, ⟨fun c => ?_, fun c₁ c₂ hconf heq => ?_⟩⟩
    · dsimp only
      omega
    · dsimp only at heq
      exact hσ c₁ c₂ hconf (Fin.ext (by omega))
  · rintro ⟨σ, hbd, hconf⟩
    refine ⟨fun c => ⟨σ c - 1, by have := hbd c; omega⟩, fun c₁ c₂ hc heq => ?_⟩
    have h1 := hbd c₁
    have h2 := hbd c₂
    have hval : σ c₁ - 1 = σ c₂ - 1 := congrArg Fin.val heq
    exact hconf c₁ c₂ hc (by omega)

/-- Scheduling feasibility is monotone in the number of available time slots. -/
theorem CourseConflict.canSchedule_mono {inst : CourseConflict C} {m k : ℕ} (hmk : m ≤ k)
    (hm : inst.CanSchedule m) : inst.CanSchedule k := by
  obtain ⟨σ, hσ⟩ := hm
  exact ⟨fun c => Fin.castLE hmk (σ c), fun c₁ c₂ hc heq =>
    hσ c₁ c₂ hc (Fin.castLE_injective hmk heq)⟩

/-- Scheduling with `≤ k` time slots is equivalent to scheduling with `k` time slots. -/
theorem CourseConflict.canScheduleLe_iff_canSchedule (inst : CourseConflict C) (k : ℕ) :
    inst.CanScheduleLe k ↔ inst.CanSchedule k :=
  ⟨fun ⟨_, hmk, hm⟩ => inst.canSchedule_mono hmk hm, fun hk => ⟨k, le_rfl, hk⟩⟩

/-- Minimum number of time slots needed to schedule `inst` (`main.tex:286`, `main.tex:292`). -/
noncomputable def CourseConflict.minTimeSlots (inst : CourseConflict C) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : inst.CanSchedule k), (k : ℕ∞)

/-- Convert a simple graph `G = (V, E)` into a Course Scheduling instance with `C = V` and
`Conflict = {(u, v) | G.Adj u v}` (`main.tex:316-320`). -/
def CourseConflict.ofSimpleGraph {V : Type*} (G : SimpleGraph V) : CourseConflict V where
  conflict := {e | G.Adj e.1 e.2}

/-- Characterization of valid 1-indexed slot assignments for `CourseConflict.ofSimpleGraph G`. -/
theorem isValidSlotAssignment_ofSimpleGraph_iff {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : V → ℕ) :
    (CourseConflict.ofSimpleGraph G).IsValidSlotAssignment k σ ↔
      (∀ v : V, 1 ≤ σ v ∧ σ v ≤ k) ∧ ∀ u v : V, G.Adj u v → σ u ≠ σ v :=
  Iff.rfl

/-- **Claim 1 (Abstract `SimpleGraph` form, `main.tex:324-330`)**: a simple graph `G` is
`k`-colorable if and only if the corresponding course scheduling instance can be scheduled with
`≤ k` time slots. -/
theorem claim_colorable_iff_canScheduleLe {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    G.Colorable k ↔ (CourseConflict.ofSimpleGraph G).CanScheduleLe k := by
  rw [CourseConflict.canScheduleLe_iff_canSchedule]
  constructor
  · rintro ⟨χ⟩
    exact ⟨χ, fun _ _ h => χ.valid h⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨SimpleGraph.Coloring.mk σ fun {u v} h => hσ u v h⟩

/-- The minimum number of time slots for `CourseConflict.ofSimpleGraph G` equals the chromatic
number `G.chromaticNumber` (`main.tex:292`). -/
theorem minTimeSlots_ofSimpleGraph {V : Type*} (G : SimpleGraph V) :
    (CourseConflict.ofSimpleGraph G).minTimeSlots = G.chromaticNumber := by
  unfold CourseConflict.minTimeSlots SimpleGraph.chromaticNumber
  congr 1
  ext k
  have hiff : (CourseConflict.ofSimpleGraph G).CanSchedule k ↔ G.Colorable k :=
    ((CourseConflict.ofSimpleGraph G).canScheduleLe_iff_canSchedule k).symm.trans
      (claim_colorable_iff_canScheduleLe G k).symm
  simp [hiff]

end AbstractCSP

/-! ### Decision Problem Encoding and NP Membership (Theorem 2, Part 1) -/

section DecisionProblem

/-- A finite decision instance `(C, Conflict, k)` of the **Course Scheduling Problem (CSP)**
(Definition 2 and Section 3.3, `main.tex:280-321`): a list of declared courses `courses`, a list of
conflict pairs `conflicts`, and a slot bound `maxSlots`. -/
@[ext]
structure CourseSchedulingInstance where
  /-- Declared courses `C`. -/
  courses : List ℕ
  /-- Conflict pairs `(c_i, c_j) ∈ Conflict`. -/
  conflicts : List (ℕ × ℕ)
  /-- Maximum number of allowed time slots `k`. -/
  maxSlots : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Underlying `Cslib.Complexity.Graph` formed by viewing courses as vertices and conflicts as
edges (`main.tex:292`). -/
@[expose]
def CourseSchedulingInstance.toConflictGraph (inst : CourseSchedulingInstance) : Graph :=
  ⟨inst.courses, inst.conflicts⟩

/-- Binary encoding of `CourseSchedulingInstance` via `encPair encGraph encNat`, representing
`(courses, conflicts, maxSlots)` as `((courses, conflicts), maxSlots)`. -/
@[expose]
def encCourseScheduling : CourseSchedulingInstance ↪ List Bool :=
  (⟨fun inst => (inst.toConflictGraph, inst.maxSlots), fun a b h => by
    cases a; cases b
    simp only [CourseSchedulingInstance.toConflictGraph, Prod.mk.injEq, Graph.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    rfl⟩ : CourseSchedulingInstance ↪ Graph × ℕ).trans (encPair encGraph encNat)

/-- Unfolding identity for `encCourseScheduling`. -/
theorem encCourseScheduling_apply (inst : CourseSchedulingInstance) :
    encCourseScheduling inst = encPair encGraph encNat (inst.toConflictGraph, inst.maxSlots) := rfl

private theorem computableInDegree_toPair :
    ComputableInDegree
      (fun inst : CourseSchedulingInstance => (inst.toConflictGraph, inst.maxSlots))
      encCourseScheduling (encPair encGraph encNat) 1 1 :=
  ComputableInDegree.of_eq fun _ => rfl

/-- Extracting the underlying conflict graph of a `CourseSchedulingInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_toConflictGraph {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → CourseSchedulingInstance} (hf : ComputableInPolyTime f enc encCourseScheduling) :
    ComputableInPolyTime (fun x => (f x).toConflictGraph) enc encGraph :=
  (ComputableInPolyTime.fst encGraph encNat).comp
    (computableInDegree_toPair.computableInPolyTime.comp hf)

/-- Extracting `courses` from a `CourseSchedulingInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_courses {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → CourseSchedulingInstance} (hf : ComputableInPolyTime f enc encCourseScheduling) :
    ComputableInPolyTime (fun x => (f x).courses) enc (encList encNat) :=
  encGraph_vertices_polyTime (computableInPolyTime_toConflictGraph hf)

/-- Extracting `conflicts` from a `CourseSchedulingInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_conflicts {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → CourseSchedulingInstance} (hf : ComputableInPolyTime f enc encCourseScheduling) :
    ComputableInPolyTime (fun x => (f x).conflicts) enc (encList (encPair encNat encNat)) :=
  encGraph_edges_polyTime (computableInPolyTime_toConflictGraph hf)

/-- Extracting `maxSlots` from a `CourseSchedulingInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_maxSlots {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → CourseSchedulingInstance} (hf : ComputableInPolyTime f enc encCourseScheduling) :
    ComputableInPolyTime (fun x => (f x).maxSlots) enc encNat :=
  (ComputableInPolyTime.snd encGraph encNat).comp
    (computableInDegree_toPair.computableInPolyTime.comp hf)

private theorem computableInDegree_ofPair :
    ComputableInDegree
      (fun p : Graph × ℕ => (⟨p.1.vertices, p.1.edges, p.2⟩ : CourseSchedulingInstance))
      (encPair encGraph encNat) encCourseScheduling 1 1 :=
  ComputableInDegree.of_eq fun _ => rfl

/-- Constructing a `CourseSchedulingInstance` from polynomial-time components is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_mkCourseScheduling {γ : Type} {enc : γ ↪ List Bool}
    {cs : γ → List ℕ} {es : γ → List (ℕ × ℕ)} {k : γ → ℕ}
    (hcs : ComputableInPolyTime cs enc (encList encNat))
    (hes : ComputableInPolyTime es enc (encList (encPair encNat encNat)))
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => (⟨cs x, es x, k x⟩ : CourseSchedulingInstance))
      enc encCourseScheduling := by
  have hp : ComputableInPolyTime (fun x => (Graph.mk (cs x) (es x), k x))
      enc (encPair encGraph encNat) :=
    (encGraph_mk_polyTime hcs hes).prod hk
  exact hp.trans computableInDegree_ofPair.computableInPolyTime

/-- The decision language of the **Course Scheduling Problem (CSP)** (`main.tex:280-326`):
instances `(courses, conflicts, maxSlots)` admitting a schedule `σ` assigning every declared course
a slot below `maxSlots` such that conflicting declared courses receive distinct slots. -/
def CourseScheduling : Set CourseSchedulingInstance :=
  {inst | ∃ σ : ℕ → ℕ, (∀ c ∈ inst.courses, σ c < inst.maxSlots) ∧
    ∀ c₁ ∈ inst.courses, ∀ c₂ ∈ inst.courses, (c₁, c₂) ∈ inst.conflicts → σ c₁ ≠ σ c₂}

/-- Membership characterization for `CourseScheduling` in terms of literal 1-indexed time slots
`{1, ..., maxSlots}` (Definition 2, Eq. (5), `main.tex:286-289`). -/
theorem mem_courseScheduling_iff_oneBased (inst : CourseSchedulingInstance) :
    inst ∈ CourseScheduling ↔
      ∃ σ : ℕ → ℕ, (∀ c ∈ inst.courses, 1 ≤ σ c ∧ σ c ≤ inst.maxSlots) ∧
        ∀ c₁ ∈ inst.courses, ∀ c₂ ∈ inst.courses, (c₁, c₂) ∈ inst.conflicts → σ c₁ ≠ σ c₂ := by
  constructor
  · rintro ⟨σ, hbd, hconf⟩
    refine ⟨fun c => σ c + 1, fun c hc => ?_, fun c₁ hc₁ c₂ hc₂ hpair heq => ?_⟩
    · dsimp only
      have := hbd c hc
      omega
    · dsimp only at heq
      exact hconf c₁ hc₁ c₂ hc₂ hpair (by omega)
  · rintro ⟨σ, hbd, hconf⟩
    refine ⟨fun c => σ c - 1, fun c hc => ?_, fun c₁ hc₁ c₂ hc₂ hpair heq => ?_⟩
    · dsimp only
      have := hbd c hc
      omega
    · dsimp only at heq
      have h1 := hbd c₁ hc₁
      have h2 := hbd c₂ hc₂
      exact hconf c₁ hc₁ c₂ hc₂ hpair (by omega)

/-- Membership in `CourseScheduling` with `maxSlots = k` is equivalent to schedulability with
`≤ k` time slots (`main.tex:320`, `main.tex:325`). -/
theorem mem_courseScheduling_iff_exists_le (cs : List ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    (⟨cs, es, k⟩ : CourseSchedulingInstance) ∈ CourseScheduling ↔
      ∃ m ≤ k, (⟨cs, es, m⟩ : CourseSchedulingInstance) ∈ CourseScheduling := by
  constructor
  · intro h
    exact ⟨k, le_rfl, h⟩
  · rintro ⟨m, hmk, σ, hbd, hconf⟩
    exact ⟨σ, fun c hc => lt_of_lt_of_le (hbd c hc) hmk, hconf⟩

/-- Polynomial-time schedule verifier for `CourseScheduling` (`main.tex:303-309`, Eq. (6)): checks
in `O(|C|² · |Conflict|)` time that every declared course receives a slot below `maxSlots` and
every conflicting pair of declared courses receives distinct slots. -/
def courseSchedulingCheck (x : CourseSchedulingInstance × List ℕ) : Bool :=
  x.1.courses.all fun c₁ =>
    decide (colorOf x.1.toConflictGraph x.2 c₁ < x.1.maxSlots) &&
      x.1.courses.all fun c₂ =>
        !(decide ((c₁, c₂) ∈ x.1.conflicts) &&
          decide (colorOf x.1.toConflictGraph x.2 c₁ = colorOf x.1.toConflictGraph x.2 c₂))

/-- The schedule verifier `courseSchedulingCheck` runs in polynomial time (`main.tex:305-309`). -/
theorem computableInPolyTime_courseSchedulingCheck :
    ComputableInPolyTime courseSchedulingCheck
      (encPair encCourseScheduling (encList encNat)) encBool := by
  unfold courseSchedulingCheck
  fun_prop

private theorem courseSchedulingCheck_eq_true_iff (x : CourseSchedulingInstance × List ℕ) :
    courseSchedulingCheck x = true ↔
      (∀ c ∈ x.1.courses, colorOf x.1.toConflictGraph x.2 c < x.1.maxSlots) ∧
        ∀ c₁ ∈ x.1.courses, ∀ c₂ ∈ x.1.courses, (c₁, c₂) ∈ x.1.conflicts →
          colorOf x.1.toConflictGraph x.2 c₁ ≠ colorOf x.1.toConflictGraph x.2 c₂ := by
  simp only [courseSchedulingCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · intro h
    refine ⟨fun c hc => (h c hc).1, fun c₁ hc₁ c₂ hc₂ hpair => ?_⟩
    exact ((h c₁ hc₁).2 c₂ hc₂).resolve_left (not_not.mpr hpair)
  · rintro ⟨hlt, hconf⟩ c₁ hc₁
    refine ⟨hlt c₁ hc₁, fun c₂ hc₂ => ?_⟩
    exact or_iff_not_imp_left.mpr fun hmem => hconf c₁ hc₁ c₂ hc₂ (not_not.mp hmem)

/-- **Theorem 2, Part 1 (`main.tex:303-309`)**: `CourseScheduling ∈ NP encCourseScheduling`.
Witness schedules are reindexed to values `≤ courses.length` when `maxSlots > courses.length` so
certificate length stays polynomial even with binary `maxSlots`. -/
theorem courseScheduling_mem_NP : CourseScheduling ∈ NP encCourseScheduling := by
  have hcert : ∀ inst : CourseSchedulingInstance, inst ∈ CourseScheduling →
      ∃ g : ℕ → ℕ, (∀ c ∈ inst.toConflictGraph.vertices, g c ≤ inst.toConflictGraph.vertices.length)
        ∧ courseSchedulingCheck (inst, inst.toConflictGraph.vertices.map g) = true := by
    intro inst ⟨σ, hbd, hconf⟩
    refine ⟨fun c => if inst.maxSlots ≤ inst.courses.length then σ c else inst.courses.idxOf c,
      fun c hc => ?_, (courseSchedulingCheck_eq_true_iff _).mpr ⟨fun c hc => ?_,
        fun c₁ hc₁ c₂ hc₂ hpair => ?_⟩⟩
    · split
      · exact (hbd c hc).le.trans ‹_›
      · exact (List.idxOf_lt_length_iff.mpr hc).le
    · rw [colorOf_map (G := inst.toConflictGraph) hc]
      split
      · exact hbd c hc
      · exact (List.idxOf_lt_length_iff.mpr hc).trans (Nat.lt_of_not_le ‹_›)
    · rw [colorOf_map (G := inst.toConflictGraph) hc₁,
        colorOf_map (G := inst.toConflictGraph) hc₂]
      split
      · exact hconf c₁ hc₁ c₂ hc₂ hpair
      · intro heq
        have hce : c₁ = c₂ := (List.idxOf_inj hc₁).mp heq
        subst hce
        exact hconf c₁ hc₁ c₁ hc₁ hpair rfl
  refine mem_NP_of_colorOf CourseSchedulingInstance.toConflictGraph
    computableInPolyTime_courseSchedulingCheck
    (fun inst => (encCourseScheduling_apply inst).symm ▸
      inst.toConflictGraph.length_vertices_le_encGraph.trans
        (length_le_encPair_left encGraph encNat (inst.toConflictGraph, inst.maxSlots)))
    (fun inst cs h => ⟨colorOf inst.toConflictGraph cs,
      (courseSchedulingCheck_eq_true_iff (inst, cs)).mp h⟩)
    hcert

end DecisionProblem

/-! ### Reduction from Graph Coloring, Claim 1, and Theorem 2 (Part 2) -/

section NPCompleteness

/-- **Reduction from Graph Coloring to Course Scheduling** (`main.tex:315-321`): maps a Graph
Coloring instance `(G = (V, E), k)` to the Course Scheduling instance with `C = V`, conflict list
`E` (filtered to pairs of distinct vertices to match `SimpleGraph`), and slot budget `k`. -/
def graphColoringToCSP (x : ChromaticNumberInstance) : CourseSchedulingInstance where
  courses := x.graph.vertices
  conflicts := x.graph.edges.filter fun e => decide (e.1 ≠ e.2)
  maxSlots := x.colors

/-- For any loopless graph, `graphColoringToCSP` sets `conflicts = E` verbatim (`main.tex:319`). -/
theorem graphColoringToCSP_conflicts_eq_of_loopless (x : ChromaticNumberInstance)
    (hloop : ∀ e ∈ x.graph.edges, e.1 ≠ e.2) :
    (graphColoringToCSP x).conflicts = x.graph.edges := by
  simp only [graphColoringToCSP, List.filter_eq_self, decide_eq_true_eq]
  exact hloop

/-- Linear size bound for the reduction (`main.tex:333`): `graphColoringToCSP` creates exactly
`|V|` courses and at most `|E|` conflict pairs. -/
theorem graphColoringToCSP_size (x : ChromaticNumberInstance) :
    (graphColoringToCSP x).courses.length = x.graph.vertices.length ∧
      (graphColoringToCSP x).conflicts.length ≤ x.graph.edges.length :=
  ⟨rfl, List.length_filter_le _ _⟩

/-- **Claim 1 (Decision-problem form, `main.tex:324-330`)**: a graph `G` is `k`-colorable if and
only if the reduced course scheduling instance can be scheduled with `≤ k` time slots. -/
theorem graphColoringToCSP_mem_iff (x : ChromaticNumberInstance) :
    x ∈ ChromaticNumber ↔ graphColoringToCSP x ∈ CourseScheduling := by
  rcases x with ⟨G, k⟩
  rw [mem_ChromaticNumber_iff, mem_KColoring_iff]
  constructor
  · rintro ⟨χ, hbd, hadj⟩
    refine ⟨χ, hbd, fun c₁ hc₁ c₂ hc₂ hpair => ?_⟩
    simp only [graphColoringToCSP, List.mem_filter, decide_eq_true_eq] at hpair
    exact hadj c₁ hc₁ c₂ hc₂ (Graph.toSimpleGraph_adj.mpr ⟨hpair.2, Or.inl hpair.1⟩)
  · rintro ⟨σ, hbd, hconf⟩
    refine ⟨σ, hbd, fun u hu v hv huv => ?_⟩
    obtain ⟨hne, hdir | hrev⟩ := Graph.toSimpleGraph_adj.mp huv
    · exact hconf u hu v hv (List.mem_filter.mpr ⟨hdir, decide_eq_true hne⟩)
    · exact (hconf v hv u hu (List.mem_filter.mpr ⟨hrev, decide_eq_true hne.symm⟩)).symm

/-- Fixed-`k` Graph Coloring correspondence (`main.tex:324-326`): `G ∈ KColoring k` iff
`graphColoringToCSP ⟨G, k⟩ ∈ CourseScheduling`. -/
theorem kColoring_mem_iff_graphColoringToCSP (G : Graph) (k : ℕ) :
    G ∈ KColoring k ↔ graphColoringToCSP ⟨G, k⟩ ∈ CourseScheduling :=
  graphColoringToCSP_mem_iff ⟨G, k⟩

/-- The reduction `graphColoringToCSP` is computable in polynomial time (`main.tex:332-333`). -/
theorem computableInPolyTime_graphColoringToCSP :
    ComputableInPolyTime graphColoringToCSP encChromaticNumber encCourseScheduling := by
  unfold graphColoringToCSP
  fun_prop

/-- **Polynomial-time reduction** `Graph Coloring ≤_p CSP` (`main.tex:311-335`). -/
theorem polyTimeReducible_chromaticNumber_courseScheduling :
    PolyTimeReducible encChromaticNumber encCourseScheduling ChromaticNumber CourseScheduling :=
  ⟨graphColoringToCSP, computableInPolyTime_graphColoringToCSP, graphColoringToCSP_mem_iff⟩

/-- Fixed-`k` polynomial-time reduction `KColoring k ≤_p CSP` (in particular for `k = 3`). -/
theorem polyTimeReducible_kColoring_courseScheduling (k : ℕ) :
    PolyTimeReducible encGraph encCourseScheduling (KColoring k) CourseScheduling :=
  (polyTimeReducible_KColoring_ChromaticNumber k).trans
    polyTimeReducible_chromaticNumber_courseScheduling

/-- `CourseScheduling` is NP-hard (`main.tex:311-335`). -/
theorem courseScheduling_npHard : NPHard encCourseScheduling CourseScheduling :=
  ChromaticNumber_npHard.trans polyTimeReducible_chromaticNumber_courseScheduling

/-- **Theorem 2** (`main.tex:296-298`): the Course Scheduling Problem is NP-Complete. -/
theorem courseScheduling_npComplete : NPComplete encCourseScheduling CourseScheduling :=
  ⟨courseScheduling_mem_NP, courseScheduling_npHard⟩

/-- Consequence of NP-completeness (`main.tex:340`): a polynomial-time decider for
`CourseScheduling` would imply `P = NP`. -/
theorem P_eq_NP_of_courseScheduling_mem_P (h : CourseScheduling ∈ P encCourseScheduling)
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  courseScheduling_npComplete.P_eq_NP_of_mem_P h enc

end NPCompleteness

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section Witness

/-- Concrete 3-course pairwise-conflicting triangle instance (`K₃` conflict graph) with slot
budget `k`. -/
def triangleCourseInstance (k : ℕ) : CourseSchedulingInstance where
  courses := [0, 1, 2]
  conflicts := [(0, 1), (1, 2), (0, 2)]
  maxSlots := k

/-- Positive witness: `triangleCourseInstance 3 ∈ CourseScheduling` (3 time slots suffice for 3
mutually conflicting courses). -/
theorem triangleCourseInstance_three_mem :
    triangleCourseInstance 3 ∈ CourseScheduling := by
  refine ⟨id, fun c hc => ?_, fun c₁ hc₁ c₂ hc₂ hpair => ?_⟩
  · simp only [triangleCourseInstance, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  · simp only [triangleCourseInstance, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Negative sharpness witness: `triangleCourseInstance 2 ∉ CourseScheduling` (2 time slots do not
suffice for 3 mutually conflicting courses). -/
theorem triangleCourseInstance_two_notMem :
    triangleCourseInstance 2 ∉ CourseScheduling := by
  rintro ⟨σ, hbd, hconf⟩
  have h0 : σ 0 < 2 := hbd 0 (by simp [triangleCourseInstance])
  have h1 : σ 1 < 2 := hbd 1 (by simp [triangleCourseInstance])
  have h2 : σ 2 < 2 := hbd 2 (by simp [triangleCourseInstance])
  have h01 : σ 0 ≠ σ 1 := hconf 0 (by simp [triangleCourseInstance])
    1 (by simp [triangleCourseInstance]) (by simp [triangleCourseInstance])
  have h12 : σ 1 ≠ σ 2 := hconf 1 (by simp [triangleCourseInstance])
    2 (by simp [triangleCourseInstance]) (by simp [triangleCourseInstance])
  have h02 : σ 0 ≠ σ 2 := hconf 0 (by simp [triangleCourseInstance])
    2 (by simp [triangleCourseInstance]) (by simp [triangleCourseInstance])
  omega

end Witness

end Papers.arxiv_2601_06737
