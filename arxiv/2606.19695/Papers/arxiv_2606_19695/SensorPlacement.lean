module

/-
Source paper attribution (adapted work):
* Authors: Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram
* Title: A Unified Framework for Joint Sensor Placement and Scheduling for Intrusion Detection
* Source: arXiv:2606.19695 (v1), https://arxiv.org/abs/2606.19695
* Copyright: Copyright © 2026 Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram
* License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
* Disclaimer: Provided without warranties; see CC BY 4.0 Section 5.
* Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
* Non-endorsement: The original authors and licensors do not endorse this adaptation.
-/

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Optimization.SubmodularityRatio.AdditiveWeakSubmodularity
public import PaperLib.Optimization.SubmodularityRatio.Greedy
public import Papers.arxiv_2606_19695.EquilibriumSeeking
public import Papers.arxiv_2606_19695.WeakSubmodularity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partition-Matroid Sensor Placement, Algorithm 2, and Theorem 3

This module formalizes Section 4.1 (`sensorPlacement.tex:5-30`), Section 4.2 Algorithm 2 and
Theorem 3 (`sensorPlacement.tex:96-115`, `algorithm2.tex:1-16`), and Appendix D
(`appendix.tex:541-549`) of `arXiv:2606.19695v1`:

1. **Section 4.1 (`sensorPlacement.tex:5-30`): Partition-Matroid Feasibility & Problem 2**:
   - Canonical partition matroid `sensorPartitionMatroid` via `Matroid.partitionMatroid`, unique
     sensor-assignment constraint `IsUniqueSensorAssignment` (each sensor $s \in \mathcal{V}$ is
     assigned to at most one location $\ell \in \mathcal{L}$ on $\mathcal{Q} = \mathcal{V} \times
     \mathcal{L}$), and equivalences `isUniqueSensorAssignment_iff_partitionMatroid_indep`,
     `isUniqueSensorAssignment_iff_injOn`, and `isUniqueSensorAssignment_prod_iff`.
   - Feasible placements `IsFeasiblePlacement` (Equation `(10)`), equivalence
     `isFeasiblePlacement_iff_matroid_intersection` with the intersection of
     `sensorPartitionMatroid` and the uniform budget matroid `Matroid.unifOn Set.univ B`
     (`sensorPlacement.tex:19`), product specialization `IsProductFeasiblePlacement` on
     $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$, and **Problem 2**
     optimal placement predicate `IsOptimalSensorPlacement` with finite existence
     `exists_isOptimalSensorPlacement`.
2. **Section 4.2, Algorithm 2 & Theorem 3 (`algorithm2.tex:1-16`, `sensorPlacement.tex:96-115`,
   Appendix D `appendix.tex:541-549`)**:
   - Feasible candidate pool `feasibleCandidatePool` at each greedy iteration, relational trajectory
     predicate `IsGreedyPlacementTrajectory`, and canonical rollout `canonicalGreedyPlacementSeq`
     and `greedySensorPlacement`.
   - **Theorem 3 (Equation `(15)`, Appendix D
     `appendix.tex:541-549`)**:
     `greedy_partitionMatroid_approx_sdiff`, `greedy_partitionMatroid_approx`,
     `greedy_partitionMatroid_schedulingGameValue_bound`,
     `greedy_partitionMatroid_schedulingGameValue_sdiffConst_bound`,
     `greedy_partitionMatroid_schedulingGameValue_topB_bound`,
     `greedy_partitionMatroid_schedulingGameValue_boundedConst_bound`, and
     `greedySensorPlacement_boundedConst_bound`:
     $$v(\mathcal{S}^g) \ge \frac{1}{2}\big(v(\mathcal{S}^{\mathrm{OPT}}) -
       (B - 1) \epsilon_{v, B}\big).$$

## Formalization notes

See `## Formalization Notes` in `README.md`:
- Line 4 of Algorithm 2 (`algorithm2.tex:7`) prints `While |\mathcal{S}^g| \le B` whereas Line 2
  (`algorithm2.tex:5`) and `sensorPlacement.tex:96` require termination once $|\mathcal{S}^g| = B$,
  and Line 5 (`algorithm2.tex:10`, Eq. `(14)`) prints `argmax` over $\mathcal{Q} \setminus
  \mathcal{S}^g$ without explicitly restricting to `feasibleCandidatePool` (preserving
  `IsUniqueSensorAssignment` as required by Eq. `(10)` and Appendix D). Both issues are resolved
  in `IsGreedyPlacementTrajectory` / `greedySensorPlacement` and witnessed by
  `literalAlgorithm2_counterexample`.
-/

public section

namespace Papers.arxiv_2606_19695

/-! ### Section 4.1: Partition-matroid placement constraints and Problem 2 -/

section PartitionMatroidModel

variable {Q V : Type*}

/-- **Partition matroid $\mathcal{M} = (\mathcal{Q}, \mathcal{I}_{\mathrm{loc}})$
(`sensorPlacement.tex:9-10`)**: given a candidate assignment space $\mathcal{Q}$ and sensor-identity
map $\mathrm{sensorId} : \mathcal{Q} \to \mathcal{V}$ (with $\mathrm{sensorId} = \mathrm{Prod.fst}$
when $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$), the partition matroid on $\mathcal{Q}$ whose
blocks are the fibers $\{q \in \mathcal{Q} \mid \mathrm{sensorId}(q) = s\}$ with capacity $1$ per
sensor $s \in \mathcal{V}$. -/
noncomputable def sensorPartitionMatroid (sensorId : Q → V) : Matroid Q :=
  Matroid.partitionMatroid (Set.univ : Set Q) (fun s : V ↦ {q : Q | sensorId q = s}) (fun _ ↦ 1)
    (show Pairwise (Function.onFun Disjoint (fun s : V ↦ {q : Q | sensorId q = s})) from
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))

/-- **Unique sensor-assignment constraint (`sensorPlacement.tex:8-10`)**: a placement
$\mathcal{S} \subseteq \mathcal{Q}$ assigns each sensor $s \in \mathcal{V}$ to at most one location
under the sensor-identity map $\mathrm{sensorId} : \mathcal{Q} \to \mathcal{V}$ (where
$\mathrm{sensorId} = \mathrm{Prod.fst}$ when $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$). -/
@[expose] def IsUniqueSensorAssignment [DecidableEq V] (sensorId : Q → V) (S : Finset Q) : Prop :=
  ∀ s : V, ({q ∈ S | sensorId q = s}).card ≤ 1

/-- Unique sensor-assignment of $\mathcal{S}$ is equivalent to injectivity of `sensorId` on
$\mathcal{S}$. -/
theorem isUniqueSensorAssignment_iff_injOn [DecidableEq V] (sensorId : Q → V) (S : Finset Q) :
    IsUniqueSensorAssignment sensorId S ↔ Set.InjOn sensorId (S : Set Q) := by
  constructor
  · intro h a ha b hb hab
    have hcard := h (sensorId b)
    have ha_mem : a ∈ ({q ∈ S | sensorId q = sensorId b} : Finset Q) :=
      Finset.mem_filter.mpr ⟨ha, hab⟩
    have hb_mem : b ∈ ({q ∈ S | sensorId q = sensorId b} : Finset Q) :=
      Finset.mem_filter.mpr ⟨hb, rfl⟩
    exact Finset.card_le_one.mp hcard a ha_mem b hb_mem
  · intro hinj s
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rcases Finset.mem_filter.mp ha with ⟨haS, haId⟩
    rcases Finset.mem_filter.mp hb with ⟨hbS, hbId⟩
    exact hinj haS hbS (haId.trans hbId.symm)

/-- **Equivalence with the canonical `PaperLib` partition matroid (`sensorPlacement.tex:9-10`)**:
a finite placement $\mathcal{S} \subseteq \mathcal{Q}$ satisfies
`IsUniqueSensorAssignment sensorId S` if and only if `(S : Set Q)` is independent in
`sensorPartitionMatroid sensorId`. -/
theorem isUniqueSensorAssignment_iff_partitionMatroid_indep [DecidableEq V]
    (sensorId : Q → V) (S : Finset Q) :
    IsUniqueSensorAssignment sensorId S ↔ (sensorPartitionMatroid sensorId).Indep (S : Set Q) := by
  have hcov : (Set.univ : Set Q) ⊆ ⋃ s : V, {q : Q | sensorId q = s} := by
    intro q _
    exact Set.mem_iUnion.mpr ⟨sensorId q, rfl⟩
  rw [sensorPartitionMatroid, Matroid.partitionMatroid_indep_iff_of_subset hcov]
  refine ⟨fun h ↦ ⟨Set.subset_univ _, fun s ↦ ?_⟩, fun ⟨_, h⟩ s ↦ ?_⟩
  · have hcoe : ((S : Set Q) ∩ {q : Q | sensorId q = s}) =
        (({q ∈ S | sensorId q = s} : Finset Q) : Set Q) := by
      ext q
      simp
    rw [hcoe, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast h s
  · have hcoe : ((S : Set Q) ∩ {q : Q | sensorId q = s}) =
        (({q ∈ S | sensorId q = s} : Finset Q) : Set Q) := by
      ext q
      simp
    have hle := h s
    rw [hcoe, Set.encard_coe_eq_coe_finsetCard] at hle
    exact_mod_cast hle

/-- On the product ground set $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$
(`sensorPlacement.tex:7-10`), `IsUniqueSensorAssignment Prod.fst S` matches the paper's literal
condition $|\mathcal{S} \cap (\{s\} \times \mathcal{L})| \le 1$ for all $s \in \mathcal{V}$. -/
theorem isUniqueSensorAssignment_prod_iff {L : Type*} [DecidableEq V]
    (S : Finset (V × L)) :
    IsUniqueSensorAssignment Prod.fst S ↔
      ∀ s : V, ((S : Set (V × L)) ∩ (({s} : Set V) ×ˢ (Set.univ : Set L))).encard ≤ 1 := by
  rw [isUniqueSensorAssignment_iff_partitionMatroid_indep]
  have hcov : (Set.univ : Set (V × L)) ⊆ ⋃ s : V, {q : V × L | q.1 = s} := by
    intro q _
    exact Set.mem_iUnion.mpr ⟨q.1, rfl⟩
  rw [sensorPartitionMatroid, Matroid.partitionMatroid_indep_iff_of_subset hcov]
  refine ⟨fun ⟨_, h⟩ s ↦ ?_, fun h ↦ ⟨Set.subset_univ _, fun s ↦ ?_⟩⟩
  · have hset : ((S : Set (V × L)) ∩ (({s} : Set V) ×ˢ (Set.univ : Set L))) =
        (S : Set (V × L)) ∩ {q : V × L | q.1 = s} := by
      ext ⟨s', ℓ⟩
      simp
    rw [hset]
    simpa using h s
  · have hset : (S : Set (V × L)) ∩ {q : V × L | q.1 = s} =
        ((S : Set (V × L)) ∩ (({s} : Set V) ×ˢ (Set.univ : Set L))) := by
      ext ⟨s', ℓ⟩
      simp
    rw [hset]
    simpa using h s

/-- The empty sensor placement $\emptyset$ satisfies `IsUniqueSensorAssignment`. -/
@[simp]
theorem isUniqueSensorAssignment_empty [DecidableEq V] (sensorId : Q → V) :
    IsUniqueSensorAssignment sensorId ∅ := by
  intro s
  simp

/-- Downward-closure (hereditary property) of `IsUniqueSensorAssignment`. -/
theorem IsUniqueSensorAssignment.subset [DecidableEq V] {sensorId : Q → V} {S T : Finset Q}
    (hT : IsUniqueSensorAssignment sensorId T) (hST : S ⊆ T) :
    IsUniqueSensorAssignment sensorId S := by
  rw [isUniqueSensorAssignment_iff_injOn] at hT ⊢
  exact hT.mono hST

/-- Adjoining a candidate pair $q \in \mathcal{Q}$ to a placement $\mathcal{S}$ preserves unique
sensor assignment if and only if no pair in $\mathcal{S}$ already uses sensor
$\mathrm{sensorId}(q)$. -/
theorem isUniqueSensorAssignment_insert_iff [DecidableEq Q] [DecidableEq V]
    {sensorId : Q → V} {S : Finset Q} (hS : IsUniqueSensorAssignment sensorId S)
    {q : Q} (hq : q ∉ S) :
    IsUniqueSensorAssignment sensorId (insert q S) ↔ ∀ p ∈ S, sensorId p ≠ sensorId q := by
  rw [isUniqueSensorAssignment_iff_injOn] at hS ⊢
  rw [Finset.coe_insert, Set.injOn_insert hq]
  refine ⟨fun h p hp hid ↦ h.2 ⟨p, hp, hid⟩, fun h ↦ ⟨hS, ?_⟩⟩
  rintro ⟨p, hp, hid⟩
  exact h p hp hid

/-- **Feasible placement predicate (Equation `(10)`, `sensorPlacement.tex:14-19`)**:
a placement $\mathcal{S} \subseteq \mathcal{Q}$ belongs to $\mathcal{I}$ if each sensor is assigned
to at most one location (`IsUniqueSensorAssignment sensorId S`) and $|\mathcal{S}| \le B$. -/
@[expose] def IsFeasiblePlacement [DecidableEq V] (sensorId : Q → V) (B : ℕ) (S : Finset Q) :
    Prop :=
  IsUniqueSensorAssignment sensorId S ∧ S.card ≤ B

/-- Definitional formula for `IsFeasiblePlacement`. -/
theorem isFeasiblePlacement_def [DecidableEq V] (sensorId : Q → V) (B : ℕ) (S : Finset Q) :
    IsFeasiblePlacement sensorId B S = (IsUniqueSensorAssignment sensorId S ∧ S.card ≤ B) :=
  rfl

/-- **Matroid intersection characterization (`sensorPlacement.tex:14-19`)**:
$\mathcal{S} \in \mathcal{I}$ if and only if `(S : Set Q)` is simultaneously independent in the
partition matroid `sensorPartitionMatroid sensorId` and in the rank-$B$ uniform budget matroid
`Matroid.unifOn Set.univ B`. -/
theorem isFeasiblePlacement_iff_matroid_intersection [DecidableEq V]
    (sensorId : Q → V) (B : ℕ) (S : Finset Q) :
    IsFeasiblePlacement sensorId B S ↔
      (sensorPartitionMatroid sensorId).Indep (S : Set Q) ∧
        (Matroid.unifOn (Set.univ : Set Q) B).Indep (S : Set Q) := by
  rw [isFeasiblePlacement_def, isUniqueSensorAssignment_iff_partitionMatroid_indep,
    Matroid.unifOn_indep_iff, Set.encard_coe_eq_coe_finsetCard]
  simp

/-- Specialization of `IsFeasiblePlacement` to the Cartesian product ground set
$\mathcal{Q} = \mathcal{V} \times \mathcal{L}$ (`sensorPlacement.tex:7-19`), where each pair
$(s, \ell) \in \mathcal{V} \times \mathcal{L}$ represents placing sensor $s \in \mathcal{V}$ at
location $\ell \in \mathcal{L}$, and $\mathrm{Prod.fst}$ enforces that each sensor is assigned to
at most one location. -/
abbrev IsProductFeasiblePlacement {L : Type*} [DecidableEq V]
    (B : ℕ) (S : Finset (V × L)) : Prop :=
  IsFeasiblePlacement Prod.fst B S

/-- The empty placement $\emptyset$ is feasible for every budget $B \in \mathbb{N}$. -/
@[simp]
theorem isFeasiblePlacement_empty [DecidableEq V] (sensorId : Q → V) (B : ℕ) :
    IsFeasiblePlacement sensorId B ∅ :=
  ⟨isUniqueSensorAssignment_empty sensorId, Nat.zero_le B⟩

/-- Downward-closure (hereditary independence property) of `IsFeasiblePlacement`. -/
theorem IsFeasiblePlacement.subset [DecidableEq V] {sensorId : Q → V} {B : ℕ} {S T : Finset Q}
    (hT : IsFeasiblePlacement sensorId B T) (hST : S ⊆ T) :
    IsFeasiblePlacement sensorId B S :=
  ⟨hT.1.subset hST, (Finset.card_le_card hST).trans hT.2⟩

/-- When `sensorId : Q → V` is injective on all of $Q$ (for example, in the location-subset
reduction of Corollary 1 where $\mathcal{Q} = \mathcal{L}$ and $\mathrm{sensorId} = \mathrm{id}$,
`appendix.tex:553`), every subset $\mathcal{S} \subseteq \mathcal{Q}$ satisfies
`IsUniqueSensorAssignment`, so `IsFeasiblePlacement sensorId B S` reduces to $|\mathcal{S}| \le B$.
-/
theorem isFeasiblePlacement_iff_card_le_of_injective [DecidableEq V]
    {sensorId : Q → V} (hinj : Function.Injective sensorId) (B : ℕ) (S : Finset Q) :
    IsFeasiblePlacement sensorId B S ↔ S.card ≤ B := by
  rw [isFeasiblePlacement_def, isUniqueSensorAssignment_iff_injOn]
  exact and_iff_right hinj.injOn

/-- Finite family $\mathcal{I} \subseteq 2^{\mathcal{Q}}$ of all feasible sensor placements on a
finite candidate set $\mathcal{Q}$. -/
noncomputable def feasiblePlacements (Q : Type*) {V : Type*} [Fintype Q]
    [DecidableEq V] (sensorId : Q → V) (B : ℕ) : Finset (Finset Q) :=
  @Finset.filter (Finset Q) (fun S ↦ IsUniqueSensorAssignment sensorId S ∧ S.card ≤ B)
    (Classical.decPred _) (Finset.univ : Finset (Finset Q))

@[simp, grind =]
theorem mem_feasiblePlacements_iff [Fintype Q] [DecidableEq V]
    {sensorId : Q → V} {B : ℕ} {S : Finset Q} :
    S ∈ feasiblePlacements Q sensorId B ↔ IsFeasiblePlacement sensorId B S := by
  simp [feasiblePlacements, IsFeasiblePlacement]

/-- `feasiblePlacements Q sensorId B` is always nonempty since $\emptyset \in \mathcal{I}$. -/
theorem feasiblePlacements_nonempty [Fintype Q] [DecidableEq V]
    (sensorId : Q → V) (B : ℕ) :
    (feasiblePlacements Q sensorId B).Nonempty :=
  ⟨∅, mem_feasiblePlacements_iff.mpr (isFeasiblePlacement_empty sensorId B)⟩

/-- **Problem 2 (`sensorPlacement.tex:21-27`)**: a sensor placement
$\mathcal{S}^\star \subseteq \mathcal{Q}$ is an optimal solution to the `SENSE` problem if
$\mathcal{S}^\star \in \mathcal{I}$ and $v(\mathcal{S}) \le v(\mathcal{S}^\star)$ for every
feasible placement $\mathcal{S} \in \mathcal{I}$. -/
@[expose] def IsOptimalSensorPlacement {Θ J : Type*} [DecidableEq Q] [DecidableEq V]
    [Fintype Θ] [Fintype J]
    (M : SensingModel Q Θ J) (sensorId : Q → V) (B : ℕ) (S_opt : Finset Q) : Prop :=
  IsFeasiblePlacement sensorId B S_opt ∧
    ∀ S : Finset Q, IsFeasiblePlacement sensorId B S →
      schedulingGameValue M S ≤ schedulingGameValue M S_opt

/-- On any finite candidate set $\mathcal{Q}$, Problem 2 admits an optimal sensor placement
$\mathcal{S}^\star \in \mathcal{I}$. -/
theorem exists_isOptimalSensorPlacement {Θ J : Type*}
    [Finite Q] [DecidableEq Q] [DecidableEq V] [Fintype Θ] [Fintype J]
    (M : SensingModel Q Θ J) (sensorId : Q → V) (B : ℕ) :
    ∃ S_opt : Finset Q, IsOptimalSensorPlacement M sensorId B S_opt := by
  cases nonempty_fintype Q
  obtain ⟨S_opt, hmem, hmax⟩ :=
    Finset.exists_max_image (feasiblePlacements Q sensorId B) (schedulingGameValue M)
      (feasiblePlacements_nonempty sensorId B)
  refine ⟨S_opt, mem_feasiblePlacements_iff.mp hmem, fun S hS ↦ ?_⟩
  exact hmax S (mem_feasiblePlacements_iff.mpr hS)

end PartitionMatroidModel

/-! ### Section 4.2 & Algorithm 2: Greedy sensor placement and Theorem 3 -/

section GreedySensorPlacement

variable {Q V : Type*} [DecidableEq Q] [DecidableEq V]

/-- **Feasible candidate pool at a greedy iteration (`algorithm2.tex:10`,
`sensorPlacement.tex:10-19`)**: given a current placement $\mathcal{S} \subseteq \mathcal{Q}$, the
set of candidate assignments $q \in \mathcal{Q} \setminus \mathcal{S}$ whose addition preserves
the partition-matroid constraint `IsUniqueSensorAssignment sensorId (insert q S)`. -/
noncomputable abbrev feasibleCandidatePool [Fintype Q]
    (sensorId : Q → V) (S : Finset Q) : Finset Q :=
  Optimization.feasiblePartitionPool sensorId S

theorem mem_feasibleCandidatePool_iff [Fintype Q] {sensorId : Q → V} {S : Finset Q} {q : Q} :
    q ∈ feasibleCandidatePool sensorId S ↔
      q ∉ S ∧ IsUniqueSensorAssignment sensorId (insert q S) :=
  Optimization.mem_feasiblePartitionPool_iff.trans
    (and_congr_right fun _ ↦ (isUniqueSensorAssignment_iff_injOn sensorId (insert q S)).symm)

/-- When $\mathcal{S}$ satisfies `IsUniqueSensorAssignment`, $q \in \mathrm{feasibleCandidatePool}\
\mathrm{sensorId}\ S$ if and only if $q \notin S$ and no pair in $S$ already uses sensor
$\mathrm{sensorId}(q)$. -/
theorem mem_feasibleCandidatePool_iff_forall_sensorId_ne [Fintype Q]
    {sensorId : Q → V} {S : Finset Q} (hS : IsUniqueSensorAssignment sensorId S) {q : Q} :
    q ∈ feasibleCandidatePool sensorId S ↔ q ∉ S ∧ ∀ p ∈ S, sensorId p ≠ sensorId q :=
  Optimization.mem_feasiblePartitionPool_iff_forall_ne
    ((isUniqueSensorAssignment_iff_injOn sensorId S).mp hS)

omit [DecidableEq V] in
/-- When `sensorId : Q → V` is injective on all of $Q$, `feasibleCandidatePool sensorId S` is simply
the complement `Finset.univ \ S`. -/
theorem feasibleCandidatePool_eq_univ_sdiff_of_injective [Fintype Q]
    {sensorId : Q → V} (hinj : Function.Injective sensorId) (S : Finset Q) :
    feasibleCandidatePool sensorId S = (Finset.univ : Finset Q) \ S :=
  Optimization.feasiblePartitionPool_eq_univ_sdiff_of_injective hinj S

omit [DecidableEq V] in
/-- **Relational specification of Algorithm 2 (*Greedy Algorithm for SENSE*, `algorithm2.tex:1-16`,
`sensorPlacement.tex:96-100`)**: a sequence of subsets $S_0, S_1, \dots, S_B \subseteq \mathcal{Q}$
and chosen elements $s_0, \dots, s_{B-1} \in \mathcal{Q}$ is a valid $B$-step greedy placement
trajectory for objective $f : \mathrm{Finset}\ Q \to \mathbb{R}$ if $S_0 = \emptyset$ and at each
step $r < B$ (terminating once $|S_B| = B$, per `sensorPlacement.tex:96`),
$s_r \in \mathrm{feasibleCandidatePool}\ \mathrm{sensorId}\ (S_r)$,
$S_{r+1} = \mathrm{insert}\ s_r\ S_r$, and $s_r$ maximizes the marginal gain
$f(S_r \cup \{q\}) - f(S_r)$ over all $q \in \mathrm{feasibleCandidatePool}\ \mathrm{sensorId}\
(S_r)$ (Equation `(14)`). -/
abbrev IsGreedyPlacementTrajectory [Fintype Q]
    (f : Finset Q → ℝ) (sensorId : Q → V) (B : ℕ)
    (S_seq : ℕ → Finset Q) (s_seq : ℕ → Q) : Prop :=
  Optimization.IsPartitionGreedyTrajectory f sensorId B S_seq s_seq

/-- Along any `IsGreedyPlacementTrajectory`, every prefix $S_r$ ($r \le B$) satisfies
`IsUniqueSensorAssignment` and has cardinality $|S_r| = r$. -/
theorem IsGreedyPlacementTrajectory.isUniqueSensorAssignment_and_card [Fintype Q]
    {f : Finset Q → ℝ} {sensorId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsGreedyPlacementTrajectory f sensorId B S_seq s_seq) {r : ℕ} (hr : r ≤ B) :
    IsUniqueSensorAssignment sensorId (S_seq r) ∧ (S_seq r).card = r :=
  And.imp_left (isUniqueSensorAssignment_iff_injOn sensorId (S_seq r)).mpr
    (Optimization.IsPartitionGreedyTrajectory.injOn_and_card h hr)

/-- The final placement $S_B$ of any `IsGreedyPlacementTrajectory` is feasible
(`IsFeasiblePlacement sensorId B (S_seq B)`). -/
theorem IsGreedyPlacementTrajectory.isFeasiblePlacement [Fintype Q]
    {f : Finset Q → ℝ} {sensorId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsGreedyPlacementTrajectory f sensorId B S_seq s_seq) :
    IsFeasiblePlacement sensorId B (S_seq B) :=
  ⟨(h.isUniqueSensorAssignment_and_card le_rfl).1,
    (h.isUniqueSensorAssignment_and_card le_rfl).2.le⟩

omit [DecidableEq V] in
/-- Monotonicity of `S_seq` along a $B$-step greedy trajectory: for $r_1 \le r_2 \le B$,
$S_{r_1} \subseteq S_{r_2}$. -/
theorem IsGreedyPlacementTrajectory.subset_of_le [Fintype Q]
    {f : Finset Q → ℝ} {sensorId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsGreedyPlacementTrajectory f sensorId B S_seq s_seq) {r₁ r₂ : ℕ}
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ B) :
    S_seq r₁ ⊆ S_seq r₂ :=
  Optimization.IsPartitionGreedyTrajectory.subset_of_le h hr₁₂ hr₂

omit [DecidableEq V] in
/-- For any $r < B$, the greedy step choice $s_r$ belongs to $S_B \setminus S_r$. -/
theorem IsGreedyPlacementTrajectory.s_seq_mem_and_notMem [Fintype Q]
    {f : Finset Q → ℝ} {sensorId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsGreedyPlacementTrajectory f sensorId B S_seq s_seq) {r : ℕ} (hr : r < B) :
    s_seq r ∈ S_seq B ∧ s_seq r ∉ S_seq r :=
  Optimization.IsPartitionGreedyTrajectory.s_seq_mem_and_notMem h hr

omit [DecidableEq V] in
/-- Every element $x \in S_m$ ($m \le B$) is of the form $s_r$ for some $r < m$. -/
theorem IsGreedyPlacementTrajectory.exists_lt_eq_s_seq [Fintype Q]
    {f : Finset Q → ℝ} {sensorId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsGreedyPlacementTrajectory f sensorId B S_seq s_seq) {m : ℕ} (hm : m ≤ B)
    {x : Q} (hx : x ∈ S_seq m) :
    ∃ r < m, x = s_seq r :=
  Optimization.IsPartitionGreedyTrajectory.exists_lt_eq_s_seq h hm hx

omit [DecidableEq V] in
/-- The sensor identities $\mathrm{sensorId}(s_r)$ chosen at distinct greedy iterations
$r_1, r_2 < B$ are distinct. -/
theorem IsGreedyPlacementTrajectory.injOn_sensorId_comp_s_seq [Fintype Q]
    {f : Finset Q → ℝ} {sensorId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsGreedyPlacementTrajectory f sensorId B S_seq s_seq) :
    Set.InjOn (sensorId ∘ s_seq) (Finset.range B : Set ℕ) :=
  Optimization.IsPartitionGreedyTrajectory.injOn_comp_s_seq h

omit [DecidableEq V] in
/-- Telescoping sum of single-step marginal gains along a greedy trajectory:
$\sum_{r < m} f(s_r \mid S_r) = f(S_m) - f(\emptyset)$ for all $m \le B$. -/
theorem IsGreedyPlacementTrajectory.sum_marginalReturn_eq [Fintype Q]
    {f : Finset Q → ℝ} {sensorId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsGreedyPlacementTrajectory f sensorId B S_seq s_seq) {m : ℕ} (hm : m ≤ B) :
    ∑ r ∈ Finset.range m, marginalReturn f (s_seq r) (S_seq r) = f (S_seq m) - f ∅ :=
  Optimization.IsPartitionGreedyTrajectory.sum_marginalReturn_eq h hm

omit [DecidableEq V] in
/-- **Canonical greedy step of Algorithm 2 (`algorithm2.tex:8-12`)**: selects an element
$q^\star \in \mathrm{feasibleCandidatePool}\ \mathrm{sensorId}\ S$ maximizing
`marginalReturn f q S` when the feasible candidate pool is nonempty. -/
noncomputable abbrev canonicalGreedyStep [Fintype Q]
    (f : Finset Q → ℝ) (sensorId : Q → V) (S : Finset Q) : Finset Q :=
  Optimization.canonicalPartitionGreedyStep f sensorId S

omit [DecidableEq V] in
/-- **Canonical greedy placement sequence of Algorithm 2 (`algorithm2.tex:6-13`)**:
$S_0 = \emptyset$ and $S_{t+1} = \mathrm{canonicalGreedyStep}\ f\ \mathrm{sensorId}\ S_t$. -/
noncomputable abbrev canonicalGreedyPlacementSeq [Fintype Q]
    (f : Finset Q → ℝ) (sensorId : Q → V) : ℕ → Finset Q :=
  Optimization.canonicalPartitionGreedySeq f sensorId

omit [DecidableEq V] in
/-- **Greedy sensor placement $\mathcal{S}^g$ returned by Line 9 of Algorithm 2
(`algorithm2.tex:14`, `sensorPlacement.tex:105`)** for the scheduling game value
$v(\mathcal{S}) = \mathrm{schedulingGameValue}\ M\ \mathcal{S}$ under budget $B$. -/
@[expose] noncomputable def greedySensorPlacement {Θ J : Type*} [Fintype Q] [Fintype Θ] [Fintype J]
    (M : SensingModel Q Θ J) (sensorId : Q → V) (B : ℕ) : Finset Q :=
  canonicalGreedyPlacementSeq (schedulingGameValue M) sensorId B

omit [DecidableEq V] in
/-- Definitional formula for `greedySensorPlacement`. -/
theorem greedySensorPlacement_def {Θ J : Type*} [Fintype Q] [Fintype Θ] [Fintype J]
    (M : SensingModel Q Θ J) (sensorId : Q → V) (B : ℕ) :
    greedySensorPlacement M sensorId B =
      canonicalGreedyPlacementSeq (schedulingGameValue M) sensorId B :=
  rfl

/-- Whenever the candidate set $\mathcal{Q}$ contains at least $B$ distinct sensor identities,
`canonicalGreedyPlacementSeq f sensorId` has a nonempty feasible candidate pool at every step
$r < B$ and forms a valid `IsGreedyPlacementTrajectory`. -/
theorem exists_isGreedyPlacementTrajectory_canonical [Fintype Q] [Nonempty Q]
    (f : Finset Q → ℝ) (sensorId : Q → V) {B : ℕ}
    (hB : B ≤ ((Finset.univ : Finset Q).image sensorId).card) :
    ∃ s_seq : ℕ → Q,
      IsGreedyPlacementTrajectory f sensorId B (canonicalGreedyPlacementSeq f sensorId) s_seq :=
  Optimization.exists_isPartitionGreedyTrajectory_canonical f sensorId hB

/-! ### Combinatorial exchange and weak-submodular telescoping lemmas for Theorem 3 -/

/-- **Weak-submodular set-union telescoping lemma**: for any monotone set function
$f : \mathrm{Finset}\ Q \to \mathbb{R}$, base set $T_0 \subseteq Q$, finite subset
$A \subseteq Q$, and reference subsets $S_{\mathrm{step}} : Q \to \mathrm{Finset}\ Q$, if
$f(u \mid T) - f(u \mid S_{\mathrm{step}}(u)) \le \epsilon$ (with $\epsilon \ge 0$) for every
$u \in A$ and every intermediate set $T_0 \subseteq T \subseteq T_0 \cup A$ with $u \notin T$,
then
$$f(T_0 \cup A) - f(T_0) \le \sum_{u \in A} f(u \mid S_{\mathrm{step}}(u)) + |A| \epsilon.$$ -/
private lemma sub_le_sum_marginalReturn_add_card_mul
    {f : Finset Q → ℝ} (hf : Monotone f) {ε : ℝ} (hε : 0 ≤ ε)
    (T₀ A : Finset Q) (S_step : Q → Finset Q)
    (hweak : ∀ u ∈ A, ∀ T : Finset Q, T₀ ⊆ T → T ⊆ T₀ ∪ A → u ∉ T →
      marginalReturn f u T - marginalReturn f u (S_step u) ≤ ε) :
    f (T₀ ∪ A) - f T₀ ≤
      (∑ u ∈ A, marginalReturn f u (S_step u)) + (A.card : ℝ) * ε :=
  Optimization.sub_le_sum_marginalReturn_add_card_mul hf hε T₀ A S_step hweak

/-- **General Partition-Matroid Greedy Approximation Theorem under Set-Difference Weak
Submodularity (Theorem 3 abstract engine, `sensorPlacement.tex:103-111`, Appendix D
`appendix.tex:541-549`)**: for any monotone set function $f : \mathrm{Finset}\ Q \to \mathbb{R}$
with $f(\emptyset) = 0$, any budget $B \ge 1$, any $B$-step greedy trajectory
`IsGreedyPlacementTrajectory f sensorId B S_seq s_seq`, any feasible placement
$\mathcal{S}^{\mathrm{OPT}}$ (`IsFeasiblePlacement sensorId B S_opt`), and any $\epsilon \ge 0$
bounding $f(u \mid T) - f(u \mid S) \le \epsilon$ whenever $S \subseteq T$,
$|T \setminus S| \le B$, and $u \notin T$,
$$f(S_B) \ge \frac{1}{2}\big(f(\mathcal{S}^{\mathrm{OPT}}) - (B - 1) \epsilon\big).$$ -/
theorem greedy_partitionMatroid_approx_sdiff [Fintype Q]
    {f : Finset Q → ℝ} (hf : Monotone f) (hf0 : f ∅ = 0)
    {sensorId : Q → V} {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory f sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : IsFeasiblePlacement sensorId B S_opt)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hweak : ∀ ⦃S T : Finset Q⦄, S ⊆ T → (T \ S).card ≤ B → ∀ ⦃u : Q⦄, u ∉ T →
      marginalReturn f u T - marginalReturn f u S ≤ ε) :
    (1 / 2 : ℝ) * (f S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤ f (S_seq B) :=
  Optimization.greedy_partitionMatroid_approx_sdiff hf hf0 hB hgreedy
    ((isUniqueSensorAssignment_iff_injOn sensorId S_opt).mp hopt.1) hopt.2 hε0 hweak

/-- **General Partition-Matroid Greedy Approximation Theorem for Additively Weakly Submodular
Functions (`sensorPlacement.tex:103-111`, Appendix D `appendix.tex:541-549`)**:
specialization of `greedy_partitionMatroid_approx_sdiff` to global
`IsAdditiveWeakSubmodular f ε`. -/
theorem greedy_partitionMatroid_approx [Fintype Q]
    {f : Finset Q → ℝ} (hf : Monotone f) (hf0 : f ∅ = 0)
    {sensorId : Q → V} {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory f sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : IsFeasiblePlacement sensorId B S_opt)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hweak : IsAdditiveWeakSubmodular f ε) :
    (1 / 2 : ℝ) * (f S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤ f (S_seq B) :=
  Optimization.greedy_partitionMatroid_approx hf hf0 hB hgreedy
    ((isUniqueSensorAssignment_iff_injOn sensorId S_opt).mp hopt.1) hopt.2 hε0
    (fun _ _ hST _ huT ↦ hweak hST huT)

/-- **Theorem 3 with global additive weak-submodularity bound (Equation `(15)`,
`sensorPlacement.tex:103-111`, Appendix D `appendix.tex:541-549`)**:
for a candidate set $\mathcal{Q}$, budget $B \ge 1$, any $B$-step greedy trajectory of Algorithm 2,
any feasible placement $\mathcal{S}^{\mathrm{OPT}}$, and any global additive weak-submodularity
bound $\epsilon \ge 0$,
$$v(\mathcal{S}^g) \ge \frac{1}{2}\big(v(\mathcal{S}^{\mathrm{OPT}}) - (B - 1) \epsilon\big).$$ -/
theorem greedy_partitionMatroid_schedulingGameValue_bound
    {Θ J : Type*} [Fintype Q] [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel Q Θ J) (sensorId : Q → V) {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : IsFeasiblePlacement sensorId B S_opt)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hweak : IsAdditiveWeakSubmodular (schedulingGameValue M) ε) :
    (1 / 2 : ℝ) * (schedulingGameValue M S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤
      schedulingGameValue M (S_seq B) :=
  greedy_partitionMatroid_approx (schedulingGameValue_mono M) (schedulingGameValue_empty M)
    hB hgreedy hopt hε0 hweak

/-- **Theorem 3 with the exact set-difference cardinality-$B$ weak-submodularity constant
(Equation `(15)`, `sensorPlacement.tex:103-111`, Appendix D
`appendix.tex:541-549`)**:
$$v(\mathcal{S}^g) \ge \frac{1}{2}\big(v(\mathcal{S}^{\mathrm{OPT}}) -
  (B - 1) \epsilon^{\Delta}_{v, B}\big).$$ -/
theorem greedy_partitionMatroid_schedulingGameValue_sdiffConst_bound
    {Θ J : Type*} [Fintype Q] [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel Q Θ J) (sensorId : Q → V) {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : IsFeasiblePlacement sensorId B S_opt) :
    (1 / 2 : ℝ) * (schedulingGameValue M S_opt -
      ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) B) ≤
        schedulingGameValue M (S_seq B) :=
  greedy_partitionMatroid_approx_sdiff (schedulingGameValue_mono M)
    (schedulingGameValue_empty M) hB hgreedy hopt
    (sdiffWeakSubmodularityConst_nonneg (schedulingGameValue M) B)
    (fun _ _ hST hcard _ huT ↦
      marginalReturn_sub_le_sdiffWeakSubmodularityConst (schedulingGameValue M) hST hcard huT)

/-- **Theorem 3 with the Lemma 1 top-$B$ sensor contribution bound (Equations `(13)` and `(15)`,
`sensorPlacement.tex:88-111`, Appendix C–D `appendix.tex:527-549`)**:
$$v(\mathcal{S}^g) \ge \frac{1}{2}\Big(v(\mathcal{S}^{\mathrm{OPT}}) -
  (B - 1) \cdot 2 \sum_{s \in \mathcal{S}^B} \xi(s)\Big).$$ -/
theorem greedy_partitionMatroid_schedulingGameValue_topB_bound
    {Θ J : Type*} [Fintype Q] [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel Q Θ J) (sensorId : Q → V) {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : IsFeasiblePlacement sensorId B S_opt) :
    (1 / 2 : ℝ) * (schedulingGameValue M S_opt -
      ((B - 1 : ℕ) : ℝ) * topBSensorContributionSumBound M B) ≤
        schedulingGameValue M (S_seq B) := by
  have h1 := greedy_partitionMatroid_schedulingGameValue_sdiffConst_bound
    M sensorId hB hgreedy hopt
  have h2 := sdiffWeakSubmodularityConst_schedulingGameValue_le_topB M B
  have hB1_nonneg : (0 : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul : ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) B ≤
      ((B - 1 : ℕ) : ℝ) * topBSensorContributionSumBound M B :=
    mul_le_mul_of_nonneg_left h2 hB1_nonneg
  linarith

/-- **Theorem 3 with the literal cardinality-bounded weak-submodularity constants
$\epsilon_{v, B - 1}$ and $\epsilon_{v, B}$ (Equation `(15)`,
`sensorPlacement.tex:103-111`, Appendix D `appendix.tex:541-549`)**:
using superadditivity of `schedulingGameValue M` on disjoint sensor placements
(`schedulingGameValue_superadditive`), any $B$-step greedy trajectory of Algorithm 2 satisfies both
$$v(\mathcal{S}^g) \ge \frac{1}{2}\big(v(\mathcal{S}^{\mathrm{OPT}}) -
  (B - 1) \epsilon_{v, B - 1}\big)$$
and
$$v(\mathcal{S}^g) \ge \frac{1}{2}\big(v(\mathcal{S}^{\mathrm{OPT}}) -
  (B - 1) \epsilon_{v, B}\big).$$ -/
theorem greedy_partitionMatroid_schedulingGameValue_boundedConst_bound
    {Θ J : Type*} [Fintype Q] [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel Q Θ J) (sensorId : Q → V) {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : IsFeasiblePlacement sensorId B S_opt) :
    (1 / 2 : ℝ) * (schedulingGameValue M S_opt -
      ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) (B - 1)) ≤
        schedulingGameValue M (S_seq B) ∧
      (1 / 2 : ℝ) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) B) ≤
          schedulingGameValue M (S_seq B) :=
  Optimization.greedy_partitionMatroid_approx_of_superadditive
    (schedulingGameValue_mono M) (schedulingGameValue_empty M)
    (fun _ _ hdisj ↦ schedulingGameValue_superadditive M hdisj)
    hB hgreedy ((isUniqueSensorAssignment_iff_injOn sensorId S_opt).mp hopt.1) hopt.2

/-- **Unconditional Theorem 3 for `greedySensorPlacement` with literal $\epsilon_{v, B - 1}$ and
$\epsilon_{v, B}$ (Equation `(15)`, `sensorPlacement.tex:103-111`,
Appendix D `appendix.tex:541-549`)**: holds for all $B \ge 1$ and every feasible placement
$\mathcal{S}^{\mathrm{OPT}}$ (`IsFeasiblePlacement sensorId B S_opt`) without requiring
$B \le |\mathrm{sensorId}(\mathcal{Q})|$. -/
theorem greedySensorPlacement_boundedConst_bound
    {Θ J : Type*} [Fintype Q] [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel Q Θ J) (sensorId : Q → V) {B : ℕ} (hB : 1 ≤ B)
    {S_opt : Finset Q} (hopt : IsFeasiblePlacement sensorId B S_opt) :
    (1 / 2 : ℝ) * (schedulingGameValue M S_opt -
      ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) (B - 1)) ≤
        schedulingGameValue M (greedySensorPlacement M sensorId B) ∧
      (1 / 2 : ℝ) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) B) ≤
          schedulingGameValue M (greedySensorPlacement M sensorId B) :=
  Optimization.canonicalPartitionGreedySeq_approx_of_superadditive
    (schedulingGameValue_mono M) (schedulingGameValue_empty M)
    (fun _ _ hdisj ↦ schedulingGameValue_superadditive M hdisj)
    sensorId hB ((isUniqueSensorAssignment_iff_injOn sensorId S_opt).mp hopt.1) hopt.2

end GreedySensorPlacement

/-! ### Algorithm 2 counterexample witness (see `## Formalization Notes` in `README.md`) -/

section Algorithm2Counterexamples

/-- Literal unconstrained greedy step from Line 5 (`algorithm2.tex:10`, Eq. `(14)`) maximizing
`marginalReturn f · S` over all remaining candidates $\mathcal{Q} \setminus S$ without enforcing
the partition-matroid constraint `feasibleCandidatePool`. -/
noncomputable def literalUnconstrainedGreedyStep {Q : Type*} [Fintype Q] [DecidableEq Q]
    (f : Finset Q → ℝ) (S : Finset Q) : Finset Q :=
  greedyPoolStep (marginalReturn f) ((Finset.univ : Finset Q) \ S) S

/-- Iterated greedy sequence starting from $\emptyset$ using `literalUnconstrainedGreedyStep`. -/
noncomputable def literalUnconstrainedGreedySeq {Q : Type*} [Fintype Q] [DecidableEq Q]
    (f : Finset Q → ℝ) : ℕ → Finset Q
  | 0 => ∅
  | t + 1 => literalUnconstrainedGreedyStep f (literalUnconstrainedGreedySeq f t)

/-- Concrete $[0, 1]$-normalized `SensingModel` on $\mathcal{Q} = \mathrm{Fin}\ 2 \times
\mathrm{Fin}\ 2$ with $\Theta = \mathrm{Fin}\ 1$, $J = \mathrm{Fin}\ 1$, uniform detection
probability $p_{\mathrm{detect}} = 1 - e^{-1/8}$, and coverage counts $V_{(0,0)} = 3$,
$V_{(0,1)} = 2$, $V_{(1,0)} = 1$, $V_{(1,1)} = 0$. -/
noncomputable def greedyViolationSensingModel :
    SensingModel (Fin 2 × Fin 2) (Fin 1) (Fin 1) where
  pMin _ := 1 / 16
  pMax _ := 1 - Real.exp (-1 / 2)
  pDetect _ := 1 - Real.exp (-1 / 8)
  coverageCount q _ _ :=
    if q = (0, 0) then 3 else if q = (0, 1) then 2 else if q = (1, 0) then 1 else 0
  pMin_pos _ := by norm_num
  pMin_lt_pMax _ := by
    have h1 : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
    linarith
  pMax_lt_one _ := sub_lt_self 1 (Real.exp_pos (-1 / 2))
  pMin_le_pDetect _ := by
    have h1 : Real.exp (-1 / 8 : ℝ) ≤ 8 / 9 := by
      rw [show (-1 / 8 : ℝ) = -(1 / 8) by norm_num, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 8 : ℝ)])
    linarith
  pDetect_le_pMax _ := by
    have h1 : Real.exp (-1 / 2 : ℝ) ≤ Real.exp (-1 / 8 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    linarith

private lemma subGameMatrix_greedyViolationSensingModel (q : Fin 2 × Fin 2) (k j : Fin 1) :
    subGameMatrix greedyViolationSensingModel q k j =
      if q = (0, 0) then 3 / 8
      else if q = (0, 1) then 2 / 8
      else if q = (1, 0) then 1 / 8
      else 0 := by
  rw [subGameMatrix_def]
  have hlog : Real.log (1 - greedyViolationSensingModel.pDetect q) = -1 / 8 := by
    change Real.log (1 - (1 - Real.exp (-1 / 8))) = -1 / 8
    rw [sub_sub_cancel, Real.log_exp]
  rw [hlog]
  dsimp [greedyViolationSensingModel]
  split_ifs <;> norm_num

private lemma schedulingGameValue_greedyViolationSensingModel (S : Finset (Fin 2 × Fin 2)) :
    schedulingGameValue greedyViolationSensingModel S =
      ∑ q ∈ S, subGameMatrix greedyViolationSensingModel q 0 0 := by
  let A := defenderPayoffMatrix greedyViolationSensingModel S
  have hA : ∀ (i : S → Fin 1) (j : Fin 1),
      A i j = ∑ q ∈ S, subGameMatrix greedyViolationSensingModel q 0 0 := by
    intro i j
    dsimp [A]
    rw [defenderPayoffMatrix_eq_sum_subGameMatrix]
    calc
      ∑ q : S, subGameMatrix greedyViolationSensingModel q.1 (i q) j
          = ∑ q : S, subGameMatrix greedyViolationSensingModel q.1 0 0 := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Subsingleton.elim (i q) 0, Subsingleton.elim j 0]
      _ = ∑ q ∈ S, subGameMatrix greedyViolationSensingModel q 0 0 :=
            Finset.sum_coe_sort S (fun q ↦ subGameMatrix greedyViolationSensingModel q 0 0)
  obtain ⟨xStar, yStar, _, hval⟩ := exists_isZeroSumNashEquilibrium_and_value A
  rw [schedulingGameValue_def, hval, expectedGamePayoff_def]
  simp_rw [hA, ← Finset.mul_sum, yStar.total_of_fintype, mul_one, ← Finset.sum_mul,
    xStar.total_of_fintype, one_mul]

private lemma marginalReturn_greedyViolationSensingModel
    (S : Finset (Fin 2 × Fin 2)) (q : Fin 2 × Fin 2) :
    marginalReturn (schedulingGameValue greedyViolationSensingModel) q S =
      if q ∈ S then 0 else subGameMatrix greedyViolationSensingModel q 0 0 := by
  rw [marginalReturn_def, schedulingGameValue_greedyViolationSensingModel,
    schedulingGameValue_greedyViolationSensingModel]
  split_ifs with hq
  · rw [Finset.insert_eq_of_mem hq, sub_self]
  · rw [Finset.sum_insert hq, add_sub_cancel_right]

/-- **Counterexample 3 (Note 3 in `## Formalization Notes` of `README.md`: Algorithm 2 loop
bound and partition-matroid candidate filter, `algorithm2.tex:7,10`, `sensorPlacement.tex:96`)**:
on `greedyViolationSensingModel` with budget $B = 2$ and `sensorId = Prod.fst`:
1. Running $B$ unconstrained greedy steps over $\mathcal{Q} \setminus \mathcal{S}$ returns
   $\{(0, 0), (0, 1)\}$, assigning sensor $0$ to two locations and violating
   `IsUniqueSensorAssignment Prod.fst` (hence `¬ IsProductFeasiblePlacement 2`).
2. Executing the extra step triggered by `While |\mathcal{S}^g| \le B` (`algorithm2.tex:7`,
   reaching $B + 1 = 3$ steps) returns a placement of cardinality $3 > 2$, violating both the
   budget constraint $|\mathcal{S}^g| \le 2$ (`algorithm2.tex:5`, `sensorPlacement.tex:96`) and
   `IsProductFeasiblePlacement 2`.
3. By contrast, the repaired `greedySensorPlacement greedyViolationSensingModel Prod.fst 2`
   terminates after $2$ steps at $\{(0, 0), (1, 0)\}$, which satisfies
   `IsProductFeasiblePlacement 2` and achieves value $1 / 2$. -/
theorem literalAlgorithm2_counterexample :
    let M := greedyViolationSensingModel
    let S₂_uncon := literalUnconstrainedGreedySeq (schedulingGameValue M) 2
    let S₃_uncon := literalUnconstrainedGreedySeq (schedulingGameValue M) 3
    let S₂_rep := greedySensorPlacement M Prod.fst 2
    S₂_uncon = {(0, 0), (0, 1)} ∧
      ¬ IsUniqueSensorAssignment Prod.fst S₂_uncon ∧
      ¬ IsProductFeasiblePlacement 2 S₂_uncon ∧
      S₃_uncon.card = 3 ∧
      ¬ IsProductFeasiblePlacement 2 S₃_uncon ∧
      S₂_rep = {(0, 0), (1, 0)} ∧
      IsProductFeasiblePlacement 2 S₂_rep ∧
      schedulingGameValue M S₂_rep = 1 / 2 := by
  intro M S₂_uncon S₃_uncon S₂_rep
  have step_empty_uncon :
      literalUnconstrainedGreedyStep (schedulingGameValue M) ∅ = {(0, 0)} := by
    let D : Finset (Fin 2 × Fin 2) := Finset.univ \ ∅
    have hD : D.Nonempty := ⟨(0, 0), by decide⟩
    obtain ⟨m, hmD, heq, hmax⟩ := exists_mem_greedyPoolStep
      (score := marginalReturn (schedulingGameValue M)) (S := ∅) hD
    have h00_mem : ((0 : Fin 2), (0 : Fin 2)) ∈ D := by decide
    have hle := hmax (0, 0) h00_mem
    have hm_eq : m = (0, 0) := by
      rcases m with ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · rfl
      · rw [marginalReturn_greedyViolationSensingModel, marginalReturn_greedyViolationSensingModel,
          subGameMatrix_greedyViolationSensingModel, subGameMatrix_greedyViolationSensingModel]
          at hle
        simp only [Finset.notMem_empty, ↓reduceIte, Prod.mk.injEq, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, one_ne_zero, and_false] at hle
        exact False.elim (by norm_num at hle)
      · rw [marginalReturn_greedyViolationSensingModel, marginalReturn_greedyViolationSensingModel,
          subGameMatrix_greedyViolationSensingModel, subGameMatrix_greedyViolationSensingModel]
          at hle
        simp only [Finset.notMem_empty, ↓reduceIte, Prod.mk.injEq, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, zero_ne_one, one_ne_zero, and_true, and_self] at hle
        exact False.elim (by norm_num at hle)
      · rw [marginalReturn_greedyViolationSensingModel, marginalReturn_greedyViolationSensingModel,
          subGameMatrix_greedyViolationSensingModel, subGameMatrix_greedyViolationSensingModel]
          at hle
        simp only [Finset.notMem_empty, ↓reduceIte, Prod.mk.injEq, Fin.isValue,
          Fin.mk_one, one_ne_zero, and_false, and_true, and_self] at hle
        exact False.elim (by norm_num at hle)
    change greedyPoolStep (marginalReturn (schedulingGameValue M)) D ∅ = {(0, 0)}
    rw [heq, hm_eq]
    rfl
  have hS1_uncon : literalUnconstrainedGreedySeq (schedulingGameValue M) 1 = {(0, 0)} := by
    change literalUnconstrainedGreedyStep (schedulingGameValue M) ∅ = {(0, 0)}
    exact step_empty_uncon
  have hS2_uncon : S₂_uncon = {(0, 0), (0, 1)} := by
    change literalUnconstrainedGreedyStep (schedulingGameValue M)
      (literalUnconstrainedGreedySeq (schedulingGameValue M) 1) = {(0, 0), (0, 1)}
    rw [hS1_uncon]
    let D : Finset (Fin 2 × Fin 2) := Finset.univ \ {(0, 0)}
    have hD : D.Nonempty := ⟨(0, 1), by decide⟩
    obtain ⟨m, hmD, heq, hmax⟩ := exists_mem_greedyPoolStep
      (score := marginalReturn (schedulingGameValue M)) (S := {(0, 0)}) hD
    have h01_mem : ((0 : Fin 2), (1 : Fin 2)) ∈ D := by decide
    have hle := hmax (0, 1) h01_mem
    have hm_ne : m ≠ (0, 0) := (Finset.mem_sdiff.mp hmD).2 ∘ Finset.mem_singleton.mpr
    have hm_eq : m = (0, 1) := by
      rcases m with ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · exact False.elim (hm_ne rfl)
      · rfl
      · rw [marginalReturn_greedyViolationSensingModel, marginalReturn_greedyViolationSensingModel,
          subGameMatrix_greedyViolationSensingModel, subGameMatrix_greedyViolationSensingModel]
          at hle
        simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          zero_ne_one, one_ne_zero, and_false, and_true, and_self, ↓reduceIte] at hle
        exact False.elim (by norm_num at hle)
      · rw [marginalReturn_greedyViolationSensingModel, marginalReturn_greedyViolationSensingModel,
          subGameMatrix_greedyViolationSensingModel, subGameMatrix_greedyViolationSensingModel]
          at hle
        simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.isValue, Fin.mk_one,
          one_ne_zero, and_false, and_true, and_self, ↓reduceIte] at hle
        exact False.elim (by norm_num at hle)
    change greedyPoolStep (marginalReturn (schedulingGameValue M)) D {(0, 0)} = _
    rw [heq, hm_eq]
    ext x
    simp [Finset.mem_insert, Finset.mem_singleton, or_comm]
  have hnot_inj : ¬ IsUniqueSensorAssignment Prod.fst S₂_uncon := by
    rw [hS2_uncon]
    intro h
    have h1 := h 0
    have hcard : ({q ∈ ({(0, 0), (0, 1)} : Finset (Fin 2 × Fin 2)) | q.1 = 0} :
        Finset (Fin 2 × Fin 2)).card = 2 := by decide
    omega
  have hnot_feas2 : ¬ IsProductFeasiblePlacement 2 S₂_uncon := fun h ↦ hnot_inj h.1
  have hS3_card : S₃_uncon.card = 3 := by
    change (literalUnconstrainedGreedyStep (schedulingGameValue M) S₂_uncon).card = 3
    rw [hS2_uncon]
    let D : Finset (Fin 2 × Fin 2) := Finset.univ \ {(0, 0), (0, 1)}
    have hD : D.Nonempty := ⟨(1, 0), by decide⟩
    obtain ⟨m, hmD, heq, _⟩ := exists_mem_greedyPoolStep
      (score := marginalReturn (schedulingGameValue M)) (S := {(0, 0), (0, 1)}) hD
    have hm_not : m ∉ ({(0, 0), (0, 1)} : Finset (Fin 2 × Fin 2)) := (Finset.mem_sdiff.mp hmD).2
    change (greedyPoolStep (marginalReturn (schedulingGameValue M)) D
      {(0, 0), (0, 1)}).card = 3
    rw [heq, Finset.card_insert_of_notMem hm_not]
    decide
  have hnot_feas3 : ¬ IsProductFeasiblePlacement 2 S₃_uncon := by
    intro h
    have hc := h.2
    omega
  have hpool0 :
      Optimization.feasiblePartitionPool (Prod.fst : Fin 2 × Fin 2 → Fin 2) ∅ =
        (Finset.univ : Finset (Fin 2 × Fin 2)) \ ∅ := by
    ext q
    simp [Optimization.mem_feasiblePartitionPool_iff]
  have hS1_rep :
      canonicalGreedyPlacementSeq (schedulingGameValue M) Prod.fst 1 = {(0, 0)} := by
    change canonicalGreedyStep (schedulingGameValue M) Prod.fst ∅ = {(0, 0)}
    rw [canonicalGreedyStep, Optimization.canonicalPartitionGreedyStep, hpool0]
    exact step_empty_uncon
  have hpool1 :
      Optimization.feasiblePartitionPool (Prod.fst : Fin 2 × Fin 2 → Fin 2) {(0, 0)} =
        {(1, 0), (1, 1)} := by
    ext q
    rw [Optimization.mem_feasiblePartitionPool_iff_forall_ne (by simp)]
    rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  have hS2_rep : S₂_rep = {(0, 0), (1, 0)} := by
    change canonicalGreedyStep (schedulingGameValue M) Prod.fst
      (canonicalGreedyPlacementSeq (schedulingGameValue M) Prod.fst 1) = {(0, 0), (1, 0)}
    rw [hS1_rep, canonicalGreedyStep, Optimization.canonicalPartitionGreedyStep, hpool1]
    let D : Finset (Fin 2 × Fin 2) := {(1, 0), (1, 1)}
    have hD : D.Nonempty := ⟨(1, 0), by decide⟩
    obtain ⟨m, hmD, heq, hmax⟩ := exists_mem_greedyPoolStep
      (score := marginalReturn (schedulingGameValue M)) (S := {(0, 0)}) hD
    have h10_mem : ((1 : Fin 2), (0 : Fin 2)) ∈ D := by decide
    have hle := hmax (1, 0) h10_mem
    have hm_eq : m = (1, 0) := by
      rcases Finset.mem_insert.mp hmD with rfl | hm11
      · rfl
      · rw [Finset.mem_singleton.mp hm11, marginalReturn_greedyViolationSensingModel,
          marginalReturn_greedyViolationSensingModel, subGameMatrix_greedyViolationSensingModel,
          subGameMatrix_greedyViolationSensingModel] at hle
        simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.isValue,
          one_ne_zero, zero_ne_one, and_false, and_true, and_self, ↓reduceIte] at hle
        exact False.elim (by norm_num at hle)
    rw [heq, hm_eq]
    ext x
    simp [Finset.mem_insert, Finset.mem_singleton, or_comm]
  have hfeas_rep : IsProductFeasiblePlacement 2 S₂_rep := by
    rw [hS2_rep]
    refine ⟨fun s ↦ ?_, by decide⟩
    fin_cases s <;> decide
  have hval_rep : schedulingGameValue M S₂_rep = 1 / 2 := by
    rw [hS2_rep, schedulingGameValue_greedyViolationSensingModel,
      Finset.sum_pair (by decide), subGameMatrix_greedyViolationSensingModel,
      subGameMatrix_greedyViolationSensingModel]
    norm_num
  exact ⟨hS2_uncon, hnot_inj, hnot_feas2, hS3_card, hnot_feas3, hS2_rep, hfeas_rep, hval_rep⟩

end Algorithm2Counterexamples

attribute [nolint defsWithUnderscore]
  sensorPartitionMatroid
  IsUniqueSensorAssignment
  IsFeasiblePlacement
  IsProductFeasiblePlacement
  feasiblePlacements
  IsOptimalSensorPlacement
  feasibleCandidatePool
  IsGreedyPlacementTrajectory
  canonicalGreedyStep
  canonicalGreedyPlacementSeq
  greedySensorPlacement
  literalUnconstrainedGreedyStep
  literalUnconstrainedGreedySeq
  greedyViolationSensingModel

end Papers.arxiv_2606_19695

end

