module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Thomassen's proof and
   Filippov's proof of the Weak Jordan Theorem", arXiv:2604.04296 (v4),
   https://arxiv.org/abs/2604.04296. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04296.Basic
public import PaperLib.Topology.Connected.IntersectionGraph
public import PaperLib.Topology.MetricSpace.SetDist
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Auxiliary Metric, Graph, and Plane Topology Results

Formalization of the auxiliary topological, metric, graph-theoretic, and piecewise-linear results
from Section 1 of Martin Klazar's *"Thomassen's proof and Filippov's proof of the Weak Jordan
Theorem"* (`arXiv:2604.04296v4`):

- Closed sets and vertical half-lines (`upperVerticalRay`, `lowerVerticalRay`,
  `isClosed_union_of_isClosed`, `isClosed_upperVerticalRay`, `isClosed_lowerVerticalRay`).
- Compactness, closedness/boundedness, openness of curve complements, first-entry and last-exit
  times (`firstEnterTime`, `lastExitTime`, `exists_min_max_preimage_Icc`), positive distance between
  disjoint compact and closed sets (`setDist`, `pos_setDist_of_isCompact_isClosed`,
  `pos_setDist_of_isClosed_isCompact`, `pos_setDist_of_isCompact_isCompact`), and uniform
  continuity on compact sets and intervals.
- Connectedness under continuous maps, vertex-cut characterization of graph disconnectedness
  (`not_preconnected_simpleGraph_iff`, `not_connected_simpleGraph_iff`), connectedness via
  connected intersection graphs (`intersectionGraph`,
  `isPreconnected_iUnion_of_preconnected_intersectionGraph`,
  `isConnected_iUnion_of_connected_intersectionGraph`), and connectedness of open balls in `Plane`
  (`isPreconnected_ball_plane`, `isConnected_ball_plane`).
- PL sub-arcs (`isPLArc_restrict_Icc`, `isPLArc_lineMap`), open neighborhood reachability by PL
  arcs (`exists_ball_subset_plArc_joinsIn`), and PL arc-connectedness of open connected plane sets
  (`exists_plArc_joinsIn_of_isOpen_isConnected`).
- Coordinate extrema on compact sets (`exists_extremal_coords_of_isCompact`), non-verticality and
  non-horizontality of circuits (`exists_strict_coords_intervalImage_circuit`), splitting a circuit
  into two interior-disjoint arcs (`exists_arcs_partition_circuit`, `exists_arcs_join_circuit`),
  horizontal line intersections (`exists_mem_horizontalLine_intervalImage`), and minimal bridging
  subintervals between disjoint closed subsets of an interval
  (`exists_subinterval_disjoint_open_of_isClosed`).

## Main declarations

- `Papers.arxiv_2604_04296.isClosed_union_of_isClosed`
- `Papers.arxiv_2604_04296.upperVerticalRay`, `Papers.arxiv_2604_04296.lowerVerticalRay`,
  `Papers.arxiv_2604_04296.isClosed_upperVerticalRay`,
  `Papers.arxiv_2604_04296.isClosed_lowerVerticalRay`
- `Papers.arxiv_2604_04296.isCompact_image_of_continuous`,
  `Papers.arxiv_2604_04296.isCompact_intervalImage`,
  `Papers.arxiv_2604_04296.isClosed_and_isBounded_of_isCompact`,
  `Papers.arxiv_2604_04296.isOpen_compl_intervalImage`
- `Papers.arxiv_2604_04296.firstEnterTime`, `Papers.arxiv_2604_04296.lastExitTime`,
  `Papers.arxiv_2604_04296.exists_min_max_preimage_Icc`
- `Papers.arxiv_2604_04296.setDist`,
  `Papers.arxiv_2604_04296.pos_setDist_of_isCompact_isClosed`,
  `Papers.arxiv_2604_04296.pos_setDist_of_isClosed_isCompact`,
  `Papers.arxiv_2604_04296.pos_setDist_of_isCompact_isCompact`
- `Papers.arxiv_2604_04296.uniformContinuous_of_continuous_compact`,
  `Papers.arxiv_2604_04296.uniformContinuousOn_of_continuousOn_isCompact`,
  `Papers.arxiv_2604_04296.uniformContinuousOn_Icc_of_continuousOn`
- `Papers.arxiv_2604_04296.isConnected_image_of_continuousOn`,
  `Papers.arxiv_2604_04296.not_preconnected_simpleGraph_iff`,
  `Papers.arxiv_2604_04296.not_connected_simpleGraph_iff`,
  `Papers.arxiv_2604_04296.intersectionGraph`,
  `Papers.arxiv_2604_04296.isPreconnected_iUnion_of_preconnected_intersectionGraph`,
  `Papers.arxiv_2604_04296.isConnected_iUnion_of_connected_intersectionGraph`,
  `Papers.arxiv_2604_04296.isPreconnected_ball_plane`,
  `Papers.arxiv_2604_04296.isConnected_ball_plane`
- `Papers.arxiv_2604_04296.isPLArc_restrict_Icc`, `Papers.arxiv_2604_04296.isPLArc_lineMap`,
  `Papers.arxiv_2604_04296.exists_ball_subset_plArc_joinsIn`,
  `Papers.arxiv_2604_04296.exists_plArc_joinsIn_of_isOpen_isConnected`
- `Papers.arxiv_2604_04296.exists_extremal_coords_of_isCompact`,
  `Papers.arxiv_2604_04296.exists_strict_coords_intervalImage_circuit`,
  `Papers.arxiv_2604_04296.exists_arcs_partition_circuit`,
  `Papers.arxiv_2604_04296.exists_arcs_join_circuit`,
  `Papers.arxiv_2604_04296.exists_mem_horizontalLine_intervalImage`,
  `Papers.arxiv_2604_04296.exists_subinterval_disjoint_open_of_isClosed`

## Source correspondence

- `ThoFilPr.tex` (`\label{sec_intro}`, lines 228–580):
  - `\label{prop_uniClo}`: `isClosed_union_of_isClosed`
  - `\label{prop_imagClos}`: `upperVerticalRay`, `lowerVerticalRay`,
    `isClosed_upperVerticalRay`, `isClosed_lowerVerticalRay`
  - `\label{prop_imComp}`: `isCompact_image_of_continuous`, `isCompact_intervalImage`
  - `\label{prop_CoClBo}`: `isClosed_and_isBounded_of_isCompact`
  - `\label{prop_compOpen}`: `isOpen_compl_intervalImage`
  - `\label{prop_exitEnter}`: `firstEnterTime`, `lastExitTime`,
    `exists_min_max_preimage_Icc`
  - `\label{prop_distComSet}`, `\label{prop_distComSet1}`: `setDist`,
    `pos_setDist_of_isCompact_isClosed`, `pos_setDist_of_isClosed_isCompact`,
    `pos_setDist_of_isCompact_isCompact`
  - `\label{prop_uniCon}`: `uniformContinuous_of_continuous_compact`,
    `uniformContinuousOn_of_continuousOn_isCompact`, `uniformContinuousOn_Icc_of_continuousOn`
  - `\label{prop_conImaCon}`: `isConnected_image_of_continuousOn`
  - `\label{prop_connGr}`: `not_preconnected_simpleGraph_iff`, `not_connected_simpleGraph_iff`
  - `\label{prop_connByGr}`: `intersectionGraph`,
    `isPreconnected_iUnion_of_preconnected_intersectionGraph`,
    `isConnected_iUnion_of_connected_intersectionGraph`
  - `\label{prop_ballConn}`: `isPreconnected_ball_plane`, `isConnected_ball_plane`
  - `\label{lem_isOpen}`: `exists_ball_subset_plArc_joinsIn`
  - `\label{prop_opArcCon}`: `exists_plArc_joinsIn_of_isOpen_isConnected`
  - `\label{prop_higLow}`: `exists_extremal_coords_of_isCompact`
  - `\label{prop_CircNoSe}`: `exists_strict_coords_intervalImage_circuit`
  - `\label{prop_delCykl}`: `exists_arcs_partition_circuit`, `exists_arcs_join_circuit`
  - `\label{prop_interValu}`: `exists_mem_horizontalLine_intervalImage`
  - `\label{prop_onT}`: `exists_subinterval_disjoint_open_of_isClosed`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04296

open Metric Set Topology

private lemma continuous_coordX : Continuous coordX :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0

private lemma continuous_coordY : Continuous coordY :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1

/-! ### Closed Sets and Vertical Half-Lines -/

/-- In any metric space, the union of two closed sets is closed. -/
theorem isClosed_union_of_isClosed {M : Type*} [MetricSpace M] {X Y : Set M}
    (hX : IsClosed X) (hY : IsClosed Y) : IsClosed (X ∪ Y) :=
  hX.union hY

/-- Vertical half-line going upward from $c \in \mathrm{Plane}$. -/
def upperVerticalRay (c : Plane) : Set Plane :=
  {p : Plane | coordX p = coordX c ∧ coordY c ≤ coordY p}

/-- Definitional expansion of `upperVerticalRay`. -/
theorem upperVerticalRay_def (c : Plane) :
    upperVerticalRay c = {p : Plane | coordX p = coordX c ∧ coordY c ≤ coordY p} := rfl

@[simp]
theorem mem_upperVerticalRay_iff {c p : Plane} :
    p ∈ upperVerticalRay c ↔ coordX p = coordX c ∧ coordY c ≤ coordY p :=
  Iff.rfl

/-- Vertical half-line going downward from $c \in \mathrm{Plane}$. -/
def lowerVerticalRay (c : Plane) : Set Plane :=
  {p : Plane | coordX p = coordX c ∧ coordY p ≤ coordY c}

/-- Definitional expansion of `lowerVerticalRay`. -/
theorem lowerVerticalRay_def (c : Plane) :
    lowerVerticalRay c = {p : Plane | coordX p = coordX c ∧ coordY p ≤ coordY c} := rfl

@[simp]
theorem mem_lowerVerticalRay_iff {c p : Plane} :
    p ∈ lowerVerticalRay c ↔ coordX p = coordX c ∧ coordY p ≤ coordY c :=
  Iff.rfl

/-- Every upward vertical half-line in `Plane` is closed. -/
theorem isClosed_upperVerticalRay (c : Plane) : IsClosed (upperVerticalRay c) :=
  (isClosed_eq continuous_coordX continuous_const).inter
    (isClosed_le continuous_const continuous_coordY)

/-- Every downward vertical half-line in `Plane` is closed. -/
theorem isClosed_lowerVerticalRay (c : Plane) : IsClosed (lowerVerticalRay c) :=
  (isClosed_eq continuous_coordX continuous_const).inter
    (isClosed_le continuous_coordY continuous_const)

/-! ### Compactness, First-Entry/Last-Exit Times, Set Distance, and Uniform Continuity -/

/-- The continuous image of a compact set in a metric space is compact. -/
theorem isCompact_image_of_continuous {M N : Type*} [MetricSpace M] [MetricSpace N]
    {f : M → N} (hf : Continuous f) {X : Set M} (hX : IsCompact X) :
    IsCompact (f '' X) :=
  hX.image hf

/-- The interval image $f[[a, b]]$ of a map continuous on $[a, b]$ is compact. -/
theorem isCompact_intervalImage {f : ℝ → Plane} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    IsCompact (intervalImage f a b) :=
  isCompact_Icc.image_of_continuousOn hf

/-- Every compact subset of a metric space is closed and bounded. -/
theorem isClosed_and_isBounded_of_isCompact {M : Type*} [MetricSpace M] {X : Set M}
    (hX : IsCompact X) : IsClosed X ∧ Bornology.IsBounded X :=
  ⟨hX.isClosed, hX.isBounded⟩

/-- The complement of the interval image $f[[a, b]]$ of a continuous map $f : [a, b] \to
\mathrm{Plane}$ is open. -/
theorem isOpen_compl_intervalImage {f : ℝ → Plane} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    IsOpen (intervalImage f a b)ᶜ :=
  (isCompact_intervalImage hf).isClosed.isOpen_compl

/-- First entry parameter $t_{\min} = \inf \{t \in [a, b] \mid f(t) \in X\}$. -/
noncomputable def firstEnterTime {M : Type*} (f : ℝ → M) (a b : ℝ) (X : Set M) : ℝ :=
  sInf (Icc a b ∩ f ⁻¹' X)

/-- Definitional expansion of `firstEnterTime`. -/
theorem firstEnterTime_def {M : Type*} (f : ℝ → M) (a b : ℝ) (X : Set M) :
    firstEnterTime f a b X = sInf (Icc a b ∩ f ⁻¹' X) := rfl

/-- Last exit parameter $t_{\max} = \sup \{t \in [a, b] \mid f(t) \in X\}$. -/
noncomputable def lastExitTime {M : Type*} (f : ℝ → M) (a b : ℝ) (X : Set M) : ℝ :=
  sSup (Icc a b ∩ f ⁻¹' X)

/-- Definitional expansion of `lastExitTime`. -/
theorem lastExitTime_def {M : Type*} (f : ℝ → M) (a b : ℝ) (X : Set M) :
    lastExitTime f a b X = sSup (Icc a b ∩ f ⁻¹' X) := rfl

private lemma isCompact_preimage_Icc {M : Type*} [MetricSpace M] {X : Set M} (hX : IsClosed X)
    {f : ℝ → M} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    IsCompact (Icc a b ∩ f ⁻¹' X) :=
  isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc hX) inter_subset_left

private lemma nonempty_preimage_Icc {M : Type*} {X : Set M} {f : ℝ → M} {a b : ℝ}
    (hne : (intervalImage f a b ∩ X).Nonempty) :
    (Icc a b ∩ f ⁻¹' X).Nonempty := by
  obtain ⟨_, ⟨t, ht, rfl⟩, htX⟩ := hne
  exact ⟨t, ht, htX⟩

/-- When $X$ is closed, $f$ is continuous on $[a, b]$, and $f[[a, b]] \cap X \ne \emptyset$,
`firstEnterTime f a b X` belongs to $[a, b] \cap f^{-1}[X]$. -/
theorem firstEnterTime_mem {M : Type*} [MetricSpace M] {X : Set M} (hX : IsClosed X)
    {f : ℝ → M} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hne : (intervalImage f a b ∩ X).Nonempty) :
    firstEnterTime f a b X ∈ Icc a b ∩ f ⁻¹' X :=
  (isCompact_preimage_Icc hX hf).sInf_mem (nonempty_preimage_Icc hne)

/-- When $X$ is closed, $f$ is continuous on $[a, b]$, and $f[[a, b]] \cap X \ne \emptyset$,
`lastExitTime f a b X` belongs to $[a, b] \cap f^{-1}[X]$. -/
theorem lastExitTime_mem {M : Type*} [MetricSpace M] {X : Set M} (hX : IsClosed X)
    {f : ℝ → M} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hne : (intervalImage f a b ∩ X).Nonempty) :
    lastExitTime f a b X ∈ Icc a b ∩ f ⁻¹' X :=
  (isCompact_preimage_Icc hX hf).sSup_mem (nonempty_preimage_Icc hne)

/-- `firstEnterTime f a b X` is a lower bound for $[a, b] \cap f^{-1}[X]$. -/
theorem firstEnterTime_le {M : Type*} {f : ℝ → M} {a b : ℝ} {X : Set M}
    {t : ℝ} (ht : t ∈ Icc a b ∩ f ⁻¹' X) :
    firstEnterTime f a b X ≤ t :=
  csInf_le (bddBelow_Icc.mono inter_subset_left) ht

/-- `lastExitTime f a b X` is an upper bound for $[a, b] \cap f^{-1}[X]$. -/
theorem le_lastExitTime {M : Type*} {f : ℝ → M} {a b : ℝ} {X : Set M}
    {t : ℝ} (ht : t ∈ Icc a b ∩ f ⁻¹' X) :
    t ≤ lastExitTime f a b X :=
  le_csSup (bddAbove_Icc.mono inter_subset_left) ht

/-- No parameter strictly less than `firstEnterTime f a b X` lies in $[a, b] \cap f^{-1}[X]$. -/
theorem notMem_of_lt_firstEnterTime {M : Type*} {f : ℝ → M} {a b : ℝ} {X : Set M}
    {t : ℝ} (ht : t < firstEnterTime f a b X) :
    t ∉ Icc a b ∩ f ⁻¹' X :=
  fun hmem ↦ not_lt.mpr (firstEnterTime_le hmem) ht

/-- No parameter strictly greater than `lastExitTime f a b X` lies in $[a, b] \cap f^{-1}[X]$. -/
theorem notMem_of_lastExitTime_lt {M : Type*} {f : ℝ → M} {a b : ℝ} {X : Set M}
    {t : ℝ} (ht : lastExitTime f a b X < t) :
    t ∉ Icc a b ∩ f ⁻¹' X :=
  fun hmem ↦ not_lt.mpr (le_lastExitTime hmem) ht

/-- If $X$ is closed, $f$ is continuous on $[a, b]$, and $f[[a, b]] \cap X \ne \emptyset$, then
$[a, b] \cap f^{-1}[X]$ has both a minimum and a maximum element. -/
theorem exists_min_max_preimage_Icc {M : Type*} [MetricSpace M] {X : Set M} (hX : IsClosed X)
    {f : ℝ → M} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hne : (intervalImage f a b ∩ X).Nonempty) :
    ∃ tmin ∈ Icc a b ∩ f ⁻¹' X, ∃ tmax ∈ Icc a b ∩ f ⁻¹' X,
      ∀ t ∈ Icc a b ∩ f ⁻¹' X, tmin ≤ t ∧ t ≤ tmax :=
  ⟨firstEnterTime f a b X, firstEnterTime_mem hX hf hne,
    lastExitTime f a b X, lastExitTime_mem hX hf hne,
    fun _ ht ↦ ⟨firstEnterTime_le ht, le_lastExitTime ht⟩⟩

/-- Distance $d(X, Y) = \inf \{d(x, y) \mid x \in X, y \in Y\}$ between two sets in a
pseudo-metric space, abbreviated from `Metric.setInfDist`. -/
noncomputable abbrev setDist := @Metric.setInfDist

/-- Definitional expansion of `setDist`. -/
theorem setDist_def {M : Type*} [PseudoMetricSpace M] (X Y : Set M) :
    setDist X Y = sInf {r : ℝ | ∃ x ∈ X, ∃ y ∈ Y, dist x y = r} := by
  change Metric.setInfDist X Y = _
  rw [Metric.setInfDist_eq_sInf_dist]
  congr 1
  ext r
  simp only [mem_ofPred_eq, eq_comm]

/-- For any $x \in X$ and $y \in Y$, `setDist X Y ≤ dist x y`. -/
theorem setDist_le_dist {M : Type*} [PseudoMetricSpace M] {X Y : Set M} {x y : M}
    (hx : x ∈ X) (hy : y ∈ Y) :
    setDist X Y ≤ dist x y :=
  Metric.setInfDist_le_dist hx hy

/-- If $X$ and $Y$ are nonempty and $c \le d(x, y)$ for all $x \in X, y \in Y$, then
$c \le \mathrm{setDist}(X, Y)$. -/
theorem le_setDist_of_forall {M : Type*} [PseudoMetricSpace M] {X Y : Set M}
    (hXne : X.Nonempty) (hYne : Y.Nonempty) {c : ℝ} (h : ∀ x ∈ X, ∀ y ∈ Y, c ≤ dist x y) :
    c ≤ setDist X Y :=
  (Metric.le_setInfDist_iff hXne hYne).mpr h

/-- The distance between a nonempty compact set and a disjoint nonempty closed set in a metric
space is strictly positive. -/
theorem pos_setDist_of_isCompact_isClosed {M : Type*} [MetricSpace M] {X Y : Set M}
    (hXc : IsCompact X) (hYc : IsClosed Y) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hdisj : Disjoint X Y) :
    0 < setDist X Y :=
  Metric.setInfDist_pos_of_isCompact_isClosed_disjoint hXc hYc hXne hYne hdisj

/-- The distance between a nonempty closed set and a disjoint nonempty compact set in a metric
space is strictly positive. -/
theorem pos_setDist_of_isClosed_isCompact {M : Type*} [MetricSpace M] {X Y : Set M}
    (hXc : IsClosed X) (hYc : IsCompact Y) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hdisj : Disjoint X Y) :
    0 < setDist X Y :=
  Metric.setInfDist_pos_of_isClosed_isCompact_disjoint hXc hYc hXne hYne hdisj

/-- The distance between two disjoint nonempty compact sets in a metric space is strictly
positive. -/
theorem pos_setDist_of_isCompact_isCompact {M : Type*} [MetricSpace M] {X Y : Set M}
    (hXc : IsCompact X) (hYc : IsCompact Y) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hdisj : Disjoint X Y) :
    0 < setDist X Y :=
  Metric.setInfDist_pos_of_isCompact_isClosed_disjoint hXc hYc.isClosed hXne hYne hdisj

/-- Every continuous map from a compact metric space to a metric space is uniformly continuous. -/
theorem uniformContinuous_of_continuous_compact {M N : Type*} [MetricSpace M] [MetricSpace N]
    [CompactSpace M] {f : M → N} (hf : Continuous f) :
    UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous hf

/-- Every map continuous on a compact set $K$ is uniformly continuous on $K$. -/
theorem uniformContinuousOn_of_continuousOn_isCompact {M N : Type*} [MetricSpace M] [MetricSpace N]
    {K : Set M} (hK : IsCompact K) {f : M → N} (hf : ContinuousOn f K) :
    UniformContinuousOn f K :=
  hK.uniformContinuousOn_of_continuous hf

/-- Every map continuous on a compact interval $[a, b]$ is uniformly continuous on $[a, b]$. -/
theorem uniformContinuousOn_Icc_of_continuousOn {M : Type*} [MetricSpace M] {f : ℝ → M}
    {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    UniformContinuousOn f (Icc a b) :=
  uniformContinuousOn_of_continuousOn_isCompact isCompact_Icc hf

/-! ### Connectedness, Intersection Graphs, and PL Arc-Connectedness -/

/-- The continuous image of a connected set in a metric space is connected. -/
theorem isConnected_image_of_continuousOn {M N : Type*} [MetricSpace M] [MetricSpace N]
    {X : Set M} (hX : IsConnected X) {f : M → N} (hf : ContinuousOn f X) :
    IsConnected (f '' X) :=
  hX.image f hf

/-- A simple graph $G = \langle V, E \rangle$ is not preconnected if and only if $V$ partitions into
two nonempty disjoint sets $A$ and $B$ with no edge joining $A$ and $B$. -/
theorem not_preconnected_simpleGraph_iff {V : Type*} (G : SimpleGraph V) :
    ¬ G.Preconnected ↔
      ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = univ ∧
        ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v :=
  G.not_preconnected_iff_exists_partition

/-- A simple graph $G = \langle V, E \rangle$ is not connected if and only if $V$ is empty or
$V$ partitions into two nonempty disjoint sets $A$ and $B$ with no edge joining $A$ and $B$. -/
theorem not_connected_simpleGraph_iff {V : Type*} (G : SimpleGraph V) :
    ¬ G.Connected ↔
      IsEmpty V ∨
        ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = univ ∧
          ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v :=
  G.not_connected_iff_isEmpty_or_exists_partition

/-- The intersection graph of an indexed family of sets $X : V \to \mathrm{Set}\, M$, where
distinct indices $u \ne v$ are adjacent if and only if $X_u \cap X_v \ne \emptyset$. -/
abbrev intersectionGraph {M V : Type*} (X : V → Set M) : SimpleGraph V :=
  PaperLib.SimpleGraph.intersectionGraph X

theorem intersectionGraph_adj {M V : Type*} (X : V → Set M) {u v : V} :
    (intersectionGraph X).Adj u v ↔ u ≠ v ∧ (X u ∩ X v).Nonempty :=
  PaperLib.SimpleGraph.intersectionGraph_adj X u v

/-- The union of a family of connected sets in a metric space whose intersection graph is
preconnected is preconnected. -/
theorem isPreconnected_iUnion_of_preconnected_intersectionGraph {M V : Type*} [MetricSpace M]
    (X : V → Set M) (hX : ∀ v, IsConnected (X v))
    (hG : (intersectionGraph X).Preconnected) :
    IsPreconnected (⋃ v, X v) :=
  Set.isPreconnected_iUnion_of_preconnected_intersectionGraph X hX hG

/-- The union of a family of connected sets in a metric space whose intersection graph is
connected is connected. -/
theorem isConnected_iUnion_of_connected_intersectionGraph {M V : Type*} [MetricSpace M]
    (X : V → Set M) (hX : ∀ v, IsConnected (X v))
    (hG : (intersectionGraph X).Connected) :
    IsConnected (⋃ v, X v) :=
  Set.isConnected_iUnion_of_connected_intersectionGraph X hX hG

/-- Every open ball in `Plane` is preconnected. -/
theorem isPreconnected_ball_plane (b : Plane) (r : ℝ) :
    IsPreconnected (Metric.ball b r) :=
  (convex_ball b r).isPreconnected

/-- Every nonempty open ball in `Plane` is connected. -/
theorem isConnected_ball_plane (b : Plane) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball b r) :=
  ⟨Metric.nonempty_ball.mpr hr, isPreconnected_ball_plane b r⟩

private lemma continuousAffineMap_eq_add_smul (A : ℝ →ᴬ[ℝ] Plane) (t : ℝ) :
    A t = A 0 + t • (A 1 - A 0) := by
  have ht : AffineMap.lineMap (0 : ℝ) 1 t = t := by simp [AffineMap.lineMap_apply]
  calc A t
      = A (AffineMap.lineMap 0 1 t) := by rw [ht]
    _ = AffineMap.lineMap (A 0) (A 1) t := A.apply_lineMap 0 1 t
    _ = A 0 + t • (A 1 - A 0) := by
        rw [AffineMap.lineMap_apply]
        simp only [vsub_eq_sub, vadd_eq_add]
        module

/-- Restricting a PL arc on $[a, b]$ to a nondegenerate subinterval $[c, d] \subseteq [a, b]$
yields a PL arc on $[c, d]$. -/
theorem isPLArc_restrict_Icc {f : ℝ → Plane} {a b c d : ℝ}
    (hf : IsPLArc f a b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    IsPLArc f c d := by
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hpl : TauCeti.IsPLOn f (Icc c d) := hf.1.isPLOn.mono hsub
  obtain ⟨N, s, A, hs, hA⟩ := (TauCeti.isPLOn_Icc_iff_exists_isStrictIntervalSubdivision hcd).mp hpl
  refine ⟨⟨hcd, N, s, hs, fun k ↦ ?_⟩,
    ⟨hcd, hf.2.continuousOn.mono hsub, hf.2.injOn.mono hsub⟩⟩
  refine ⟨A k 0, A k 1 - A k 0, fun hzero ↦ ?_, fun t ht ↦ ?_⟩
  · have hlt : s k.castSucc < s k.succ := hs.apply_castSucc_lt_succ k
    have h0_mem : s k.castSucc ∈ Icc (s k.castSucc) (s k.succ) := left_mem_Icc.mpr hlt.le
    have h1_mem : s k.succ ∈ Icc (s k.castSucc) (s k.succ) := right_mem_Icc.mpr hlt.le
    have heq : f (s k.castSucc) = f (s k.succ) := by
      rw [hA k h0_mem, hA k h1_mem,
        continuousAffineMap_eq_add_smul (A k) (s k.castSucc),
        continuousAffineMap_eq_add_smul (A k) (s k.succ), hzero, smul_zero, smul_zero]
    exact hlt.ne (hf.2.injOn
      (hsub ((hs.isIntervalSubdivision.mem_Icc k.castSucc)))
      (hsub ((hs.isIntervalSubdivision.mem_Icc k.succ))) heq)
  · rw [hA k ht, continuousAffineMap_eq_add_smul (A k) t]

/-- The straight line segment parametrization $t \mapsto (1 - t) u + t v$ on $[0, 1]$ between
distinct points $u \ne v$ in `Plane` is a PL arc. -/
theorem isPLArc_lineMap {u v : Plane} (huv : u ≠ v) :
    IsPLArc (fun t : ℝ ↦ (1 - t) • u + t • v) 0 1 := by
  have hsub : Order.IsStrictIntervalSubdivision ![0, 1] (0 : ℝ) 1 := by
    rw [Order.isStrictIntervalSubdivision_iff]
    refine ⟨fun i j hij ↦ ?_, rfl, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨⟨zero_lt_one, 0, ![0, 1], hsub, fun i ↦ ?_⟩,
    ⟨zero_lt_one, Continuous.continuousOn (by fun_prop), fun x _ y _ hxy ↦ ?_⟩⟩
  · fin_cases i
    refine ⟨u, v - u, sub_ne_zero.mpr huv.symm, fun t _ ↦ ?_⟩
    change (1 - t) • u + t • v = u + t • (v - u)
    module
  · have hsmul : (x - y) • (v - u) = 0 := by
      have hsub0 : ((1 - x) • u + x • v) - ((1 - y) • u + y • v) = 0 := sub_eq_zero.mpr hxy
      have hid : ((1 - x) • u + x • v) - ((1 - y) • u + y • v) = (x - y) • (v - u) := by module
      rwa [← hid]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right (sub_ne_zero.mpr huv.symm))

private lemma intervalImage_lineMap_eq_segment (u v : Plane) :
    intervalImage (fun t : ℝ ↦ (1 - t) • u + t • v) 0 1 = segment ℝ u v := by
  rw [intervalImage_def, segment_eq_image]

private lemma eq_of_mem_segment_inter {p v w z : Plane} {B : Set Plane}
    (hconv : Convex ℝ B) (hvB : v ∈ B) (hwB : w ∈ B) (hpB : p ∉ B)
    (hw_not : w ∉ segment ℝ p v) (hz1 : z ∈ segment ℝ p v) (hz2 : z ∈ segment ℝ v w) :
    z = v := by
  obtain ⟨a₁, a₂, ha₁, _, ha12, hzp⟩ := hz1
  obtain ⟨b₁, b₂, _, hb₂, hb12, hzw⟩ := hz2
  by_cases hb₂0 : b₂ = 0
  · subst hb₂0
    have hb₁1 : b₁ = 1 := by linarith
    subst hb₁1
    rw [← hzw, one_smul, zero_smul, add_zero]
  · have hb₂_pos : 0 < b₂ := lt_of_le_of_ne hb₂ (Ne.symm hb₂0)
    have hvec : a₁ • (p - v) = b₂ • (w - v) := by
      have h1 : z - v = a₁ • (p - v) := by
        rw [← hzp, show a₂ = 1 - a₁ by linarith]
        module
      have h2 : z - v = b₂ • (w - v) := by
        rw [← hzw, show b₁ = 1 - b₂ by linarith]
        module
      exact h1.symm.trans h2
    rcases le_or_gt a₁ b₂ with hab | hba
    · exfalso
      apply hw_not
      refine ⟨a₁ / b₂, 1 - a₁ / b₂, div_nonneg ha₁ hb₂_pos.le,
        sub_nonneg.mpr ((div_le_one hb₂_pos).mpr hab), add_sub_cancel _ _, ?_⟩
      calc (a₁ / b₂) • p + (1 - a₁ / b₂) • v
          = v + (a₁ / b₂) • (p - v) := by module
        _ = v + b₂⁻¹ • (a₁ • (p - v)) := by rw [div_eq_inv_mul, mul_smul]
        _ = v + b₂⁻¹ • (b₂ • (w - v)) := by rw [hvec]
        _ = v + (b₂⁻¹ * b₂) • (w - v) := by rw [smul_smul]
        _ = v + (1 : ℝ) • (w - v) := by rw [inv_mul_cancel₀ hb₂_pos.ne']
        _ = w := by module
    · exfalso
      apply hpB
      have ha₁_pos : 0 < a₁ := hb₂_pos.trans hba
      have hp_seg : p ∈ segment ℝ v w := by
        refine ⟨1 - b₂ / a₁, b₂ / a₁, sub_nonneg.mpr ((div_le_one ha₁_pos).mpr hba.le),
          div_nonneg hb₂_pos.le ha₁_pos.le, sub_add_cancel _ _, ?_⟩
        calc (1 - b₂ / a₁) • v + (b₂ / a₁) • w
            = v + (b₂ / a₁) • (w - v) := by module
          _ = v + a₁⁻¹ • (b₂ • (w - v)) := by rw [div_eq_inv_mul, mul_smul]
          _ = v + a₁⁻¹ • (a₁ • (p - v)) := by rw [hvec]
          _ = v + (a₁⁻¹ * a₁) • (p - v) := by rw [smul_smul]
          _ = v + (1 : ℝ) • (p - v) := by rw [inv_mul_cancel₀ ha₁_pos.ne']
          _ = p := by module
      exact hconv.segment_subset hvB hwB hp_seg

private lemma exists_pos_le_forall_fin :
    ∀ (n : ℕ) (P : Fin n → ℝ), (∀ i, 0 < P i) → ∃ r > 0, ∀ i, r ≤ P i
  | 0, _, _ => ⟨1, zero_lt_one, fun i ↦ i.elim0⟩
  | m + 1, P, hP => by
    obtain ⟨r, hr, hle⟩ := exists_pos_le_forall_fin m (fun i ↦ P i.castSucc)
      fun i ↦ hP i.castSucc
    refine ⟨min r (P (Fin.last m)), lt_min hr (hP (Fin.last m)), fun i ↦ ?_⟩
    refine Fin.lastCases (min_le_right _ _) (fun j ↦ (min_le_left _ _).trans (hle j)) i

/-- If a PL arc in an open set $X \subseteq \mathrm{Plane}$ joins $u$ to $v$ ($u \ne v$), then
there is an open ball around $v$ inside $X$ every point of which can be joined to $u$ by a PL arc
in $X$. -/
theorem exists_ball_subset_plArc_joinsIn {X : Set Plane} (hX : IsOpen X)
    {u v : Plane} (huv : u ≠ v) {f : ℝ → Plane} {a b : ℝ}
    (hf : IsPLArc f a b) (hJoin : JoinsIn f a b u v X) :
    ∃ r > 0, Metric.ball v r ⊆ X ∧
      ∀ w ∈ Metric.ball v r, u ≠ w ∧ ∃ g, IsPLArc g a b ∧ JoinsIn g a b u w X := by
  obtain ⟨hab, k, p, hp, hseg⟩ := hf.1
  have hvX : v ∈ X := hJoin.2.2.2 ⟨b, right_mem_Icc.mpr hab.le, hJoin.2.2.1⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hX v hvX
  let S : Fin (k + 1) → Set Plane := fun i ↦ f '' Icc (p i.castSucc) (p i.succ)
  have hS_cpt : ∀ i, IsCompact (S i) := fun i ↦
    isCompact_Icc.image_of_continuousOn
      (hf.2.continuousOn.mono (Icc_subset_Icc (hp.isIntervalSubdivision.mem_Icc i.castSucc).1
        (hp.isIntervalSubdivision.mem_Icc i.succ).2))
  have hS_ne : ∀ i, (S i).Nonempty := fun i ↦
    ⟨f (p i.castSucc), p i.castSucc, left_mem_Icc.mpr (hp.apply_castSucc_lt_succ i).le, rfl⟩
  have hS_dist : ∀ i : Fin k, 0 < setDist (S i.castSucc) {v} := by
    intro i
    refine pos_setDist_of_isCompact_isCompact (hS_cpt i.castSucc) isCompact_singleton
      (hS_ne i.castSucc) (singleton_nonempty v) ?_
    rw [disjoint_singleton_right]
    rintro ⟨t, ht, htv⟩
    have ht_ab : t ∈ Icc a b :=
      Icc_subset_Icc (hp.isIntervalSubdivision.mem_Icc i.castSucc.castSucc).1
        (hp.isIntervalSubdivision.mem_Icc i.castSucc.succ).2 ht
    have htb : t = b := hf.2.injOn ht_ab (right_mem_Icc.mpr hab.le) (htv.trans hJoin.2.2.1.symm)
    have hlt_idx : i.castSucc.succ < Fin.last (k + 1) := by
      rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
      omega
    have hlt_p : p i.castSucc.succ < b := by
      rw [← hp.isIntervalSubdivision.apply_last]
      exact hp.strictMono hlt_idx
    linarith [ht.2]
  obtain ⟨r₂, hr₂, hr₂_le⟩ := exists_pos_le_forall_fin k
    (fun i ↦ setDist (S i.castSucc) {v}) hS_dist
  let r : ℝ := min r₁ (min (dist u v) r₂)
  have hr : 0 < r := lt_min hr₁ (lt_min (dist_pos.mpr huv) hr₂)
  have hball_sub₁ : Metric.ball v r ⊆ Metric.ball v r₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hball_X : Metric.ball v r ⊆ X := hball_sub₁.trans hball₁
  have hu_not : u ∉ Metric.ball v r := by
    rw [Metric.mem_ball, not_lt]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hdisj_prev : ∀ i : Fin k, Disjoint (S i.castSucc) (Metric.ball v r) := by
    intro i
    rw [disjoint_left]
    intro z hzS hzB
    rw [Metric.mem_ball] at hzB
    have hle : r ≤ dist z v :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans
        ((hr₂_le i).trans (setDist_le_dist hzS (mem_singleton v)))
    linarith
  let iLast : Fin (k + 1) := Fin.last k
  let pPrev : Plane := f (p iLast.castSucc)
  have hpPrev_not : pPrev ∉ Metric.ball v r := by
    cases k with
    | zero =>
      have h0 : iLast.castSucc = 0 := rfl
      have hp0 : pPrev = u := by
        dsimp [pPrev]
        rw [h0, hp.isIntervalSubdivision.apply_zero, hJoin.2.1]
      rwa [hp0]
    | succ m =>
      let j : Fin (m + 1) := Fin.last m
      have hidx : j.castSucc.succ = iLast.castSucc := by
        ext
        simp [j, iLast]
      have hp_mem : pPrev ∈ S j.castSucc := by
        refine ⟨p iLast.castSucc, ?_, rfl⟩
        rw [← hidx]
        exact right_mem_Icc.mpr (hp.apply_castSucc_lt_succ j.castSucc).le
      exact Set.disjoint_left.mp (hdisj_prev j) hp_mem
  refine ⟨r, hr, hball_X, fun w hwB ↦ ⟨fun huw ↦ hu_not (huw ▸ hwB), ?_⟩⟩
  by_cases hw_last : w ∈ S iLast
  · obtain ⟨t₀, ht₀, hft₀⟩ := hw_last
    have ht₀_ab : t₀ ∈ Icc a b :=
      Icc_subset_Icc (hp.isIntervalSubdivision.mem_Icc iLast.castSucc).1
        (hp.isIntervalSubdivision.mem_Icc iLast.succ).2 ht₀
    have hat₀ : a < t₀ := by
      refine lt_of_le_of_ne ht₀_ab.1 fun hat₀_eq ↦ hu_not ?_
      have huw : u = w := by rw [← hJoin.2.1, hat₀_eq, hft₀]
      rwa [huw]
    have hsub_arc : IsPLArc f a t₀ := isPLArc_restrict_Icc hf le_rfl hat₀ ht₀_ab.2
    refine ⟨reparam f a t₀ a b, ⟨hsub_arc.1.reparam hab, hsub_arc.2.reparam hab⟩,
      hab, ?_, ?_, ?_⟩
    · rw [reparam_left, hJoin.2.1]
    · rw [reparam_right f a t₀ a hab, hft₀]
    · rw [intervalImage_reparam f hat₀ hab]
      exact (image_mono (Icc_subset_Icc_right ht₀_ab.2)).trans hJoin.2.2.2
  · have hvw : v ≠ w := by
      rintro rfl
      have hlast : iLast.succ = Fin.last (k + 1) := Fin.succ_last k
      refine hw_last ⟨b, ?_, hJoin.2.2.1⟩
      rw [hlast, hp.isIntervalSubdivision.apply_last]
      exact right_mem_Icc.mpr (by
        rw [← hp.isIntervalSubdivision.apply_last, ← hlast]
        exact (hp.apply_castSucc_lt_succ iLast).le)
    let segMap : ℝ → Plane := fun t : ℝ ↦ (1 - t) • v + t • w
    have hsegArc : IsPLArc segMap 0 1 := isPLArc_lineMap hvw
    let g₂ : ℝ → Plane := reparam segMap 0 1 a b
    have hg₂_arc : IsPLArc g₂ a b := ⟨hsegArc.1.reparam hab, hsegArc.2.reparam hab⟩
    have hg₂_a : g₂ a = v := by simp [g₂, segMap]
    have hg₂_b : g₂ b = w := by
      change reparam segMap 0 1 a b b = w
      rw [reparam_right segMap 0 1 a hab]
      simp [segMap]
    have hg₂_img : intervalImage g₂ a b = segment ℝ v w := by
      rw [intervalImage_reparam segMap zero_lt_one hab, intervalImage_lineMap_eq_segment]
    have hdisj_g₂ : Disjoint (intervalImage f a b) (g₂ '' Ioc a b) := by
      rw [disjoint_left]
      intro z hzf hzg₂
      have hz_seg : z ∈ segment ℝ v w :=
        hg₂_img ▸ (image_mono Ioc_subset_Icc_self hzg₂)
      have hz_ne_v : z ≠ v := by
        obtain ⟨t, ht, rfl⟩ := hzg₂
        intro heq
        have htb : t = a := hg₂_arc.2.injOn (Ioc_subset_Icc_self ht)
          (left_mem_Icc.mpr hab.le) (heq.trans hg₂_a.symm)
        linarith [ht.1]
      have hcov_Icc : Icc a b = ⋃ i : Fin (k + 1), Icc (p i.castSucc) (p i.succ) :=
        (hp.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos k)).symm
      obtain ⟨t, ht, rfl⟩ := hzf
      rw [hcov_Icc, mem_iUnion] at ht
      obtain ⟨i, hti⟩ := ht
      refine Fin.lastCases (fun hti_last ↦ ?_) (fun j hti_j ↦ ?_) i hti
      · have hft_last : f t ∈ segment ℝ pPrev v := by
          obtain ⟨u₀, v₀, _, hft⟩ := hseg iLast
          have hlt_i : p iLast.castSucc < p iLast.succ := hp.apply_castSucc_lt_succ iLast
          have hden : p iLast.succ - p iLast.castSucc ≠ 0 := sub_ne_zero.mpr hlt_i.ne'
          set s : ℝ := (t - p iLast.castSucc) / (p iLast.succ - p iLast.castSucc)
          have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hti_last.1) (sub_pos.mpr hlt_i).le
          have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hlt_i)).mpr (sub_le_sub_right hti_last.2 _)
          have hp0 : pPrev = u₀ + p iLast.castSucc • v₀ :=
            hft (p iLast.castSucc) (left_mem_Icc.mpr hlt_i.le)
          have hp1 : v = u₀ + p iLast.succ • v₀ := by
            have hlast : iLast.succ = Fin.last (k + 1) := Fin.succ_last k
            rw [← hJoin.2.2.1, ← hp.isIntervalSubdivision.apply_last, ← hlast]
            exact hft (p iLast.succ) (right_mem_Icc.mpr hlt_i.le)
          refine ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, sub_add_cancel _ _, ?_⟩
          rw [hft t hti_last, hp0, hp1]
          have hmul : s * (p iLast.succ - p iLast.castSucc) = t - p iLast.castSucc :=
            div_mul_cancel₀ _ hden
          have hcoeff : (1 - s) * p iLast.castSucc + s * p iLast.succ = t := by
            have h1 : (1 - s) * p iLast.castSucc + s * p iLast.succ =
                p iLast.castSucc + s * (p iLast.succ - p iLast.castSucc) := by ring
            rw [h1, hmul, add_sub_cancel]
          change (1 - s) • (u₀ + p iLast.castSucc • v₀) + s • (u₀ + p iLast.succ • v₀) =
            u₀ + t • v₀
          rw [← hcoeff]
          module
        have hw_not_seg : w ∉ segment ℝ pPrev v := by
          intro hw_seg
          apply hw_last
          obtain ⟨a₁, a₂, ha₁, _, ha12, hwp⟩ := hw_seg
          have hlt_i : p iLast.castSucc < p iLast.succ := hp.apply_castSucc_lt_succ iLast
          let t' : ℝ := p iLast.castSucc + a₂ * (p iLast.succ - p iLast.castSucc)
          have ha₂0 : 0 ≤ a₂ := by linarith
          have ha₂1 : a₂ ≤ 1 := by linarith
          have ht'_mem : t' ∈ Icc (p iLast.castSucc) (p iLast.succ) := by
            refine ⟨le_add_of_nonneg_right (mul_nonneg ha₂0 (sub_pos.mpr hlt_i).le), ?_⟩
            have hle : a₂ * (p iLast.succ - p iLast.castSucc) ≤ p iLast.succ - p iLast.castSucc :=
              mul_le_of_le_one_left (sub_pos.mpr hlt_i).le ha₂1
            linarith
          refine ⟨t', ht'_mem, ?_⟩
          obtain ⟨u₀, v₀, _, hft⟩ := hseg iLast
          have hp0 : pPrev = u₀ + p iLast.castSucc • v₀ :=
            hft (p iLast.castSucc) (left_mem_Icc.mpr hlt_i.le)
          have hp1 : v = u₀ + p iLast.succ • v₀ := by
            have hlast : iLast.succ = Fin.last (k + 1) := Fin.succ_last k
            rw [← hJoin.2.2.1, ← hp.isIntervalSubdivision.apply_last, ← hlast]
            exact hft (p iLast.succ) (right_mem_Icc.mpr hlt_i.le)
          rw [hft t' ht'_mem, ← hwp, hp0, hp1, show a₁ = 1 - a₂ by linarith]
          dsimp [t']
          module
        exact hz_ne_v (eq_of_mem_segment_inter (convex_ball v r)
          (Metric.mem_ball_self hr) hwB hpPrev_not hw_not_seg hft_last hz_seg)
      · have hft_mem : f t ∈ S j.castSucc := ⟨t, hti_j, rfl⟩
        have hft_ball : f t ∈ Metric.ball v r :=
          (convex_ball v r).segment_subset (Metric.mem_ball_self hr) hwB hz_seg
        exact Set.disjoint_left.mp (hdisj_prev j) hft_mem hft_ball
    refine ⟨concat f g₂ a b, ⟨hf.1.concat hg₂_arc.1 (hJoin.2.2.1.trans hg₂_a.symm),
      hf.2.concat hg₂_arc.2 (hJoin.2.2.1.trans hg₂_a.symm) hdisj_g₂⟩, hab, ?_, ?_, ?_⟩
    · rw [concat_left f g₂ hab.le, hJoin.2.1]
    · rw [concat_right f g₂ hab, hg₂_b]
    · rw [intervalImage_concat f g₂ hab (hJoin.2.2.1.trans hg₂_a.symm), hg₂_img]
      exact union_subset hJoin.2.2.2
        (((convex_ball v r).segment_subset (Metric.mem_ball_self hr) hwB).trans hball_X)

/-- Any two distinct points in an open connected subset $X$ of `Plane` can be joined by a PL arc
in $X$. -/
theorem exists_plArc_joinsIn_of_isOpen_isConnected {X : Set Plane}
    (hXo : IsOpen X) (hXc : IsConnected X) {u v : Plane}
    (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) :
    ∃ f, IsPLArc f 0 1 ∧ JoinsIn f 0 1 u v X := by
  let Y : Set Plane := {x ∈ X | x = u ∨ ∃ f, IsPLArc f 0 1 ∧ JoinsIn f 0 1 u x X}
  let Z : Set Plane := X \ Y
  by_contra hnot
  have hvY : v ∉ Y := fun ⟨_, h⟩ ↦ h.elim huv.symm hnot
  have hvZ : v ∈ Z := ⟨hv, hvY⟩
  have huY : u ∈ Y := ⟨hu, Or.inl rfl⟩
  have hYo : IsOpen Y := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxX, hxu | ⟨f, hf, hJoin⟩⟩
    · subst hxu
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hXo x hxX
      refine ⟨r, hr, fun w hwB ↦ ⟨hball hwB, ?_⟩⟩
      by_cases hxw : x = w
      · exact Or.inl hxw.symm
      · refine Or.inr ⟨fun t : ℝ ↦ (1 - t) • x + t • w, isPLArc_lineMap hxw,
          zero_lt_one, by simp, by simp, ?_⟩
        rw [intervalImage_lineMap_eq_segment]
        exact ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hwB).trans hball
    · have hux : u ≠ x := by
        rw [← hJoin.2.1, ← hJoin.2.2.1]
        exact hf.2.endpoints_ne
      obtain ⟨r, hr, hball, hreach⟩ := exists_ball_subset_plArc_joinsIn hXo hux hf hJoin
      exact ⟨r, hr, fun w hwB ↦ ⟨hball hwB, Or.inr (hreach w hwB).2⟩⟩
  have hZo : IsOpen Z := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyX, hyY⟩
    have huy : u ≠ y := fun heq ↦ hyY (heq ▸ huY)
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hXo y hyX
    let r : ℝ := min r₁ (dist u y)
    have hr : 0 < r := lt_min hr₁ (dist_pos.mpr huy)
    have hball_sub₁ : Metric.ball y r ⊆ Metric.ball y r₁ :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hball_X : Metric.ball y r ⊆ X := hball_sub₁.trans hball₁
    have hu_not : u ∉ Metric.ball y r := by
      rw [Metric.mem_ball, not_lt]
      exact min_le_right _ _
    refine ⟨r, hr, fun z hzB ↦ ⟨hball_X hzB, fun hzY ↦ ?_⟩⟩
    obtain ⟨_, rfl | ⟨f, hf, hJoin⟩⟩ := hzY
    · exact hu_not hzB
    · let S : Set Plane := segment ℝ y z
      have hS_cpt : IsCompact S := by
        dsimp [S]
        rw [segment_eq_image]
        exact isCompact_Icc.image (by fun_prop)
      have hS_sub : S ⊆ X :=
        ((convex_ball y r).segment_subset (Metric.mem_ball_self hr) hzB).trans hball_X
      have hne : (intervalImage f 0 1 ∩ S).Nonempty :=
        ⟨z, ⟨1, right_mem_Icc.mpr zero_le_one, hJoin.2.2.1⟩, right_mem_segment ℝ y z⟩
      let t₀ : ℝ := firstEnterTime f 0 1 S
      have ht₀ : t₀ ∈ Icc 0 1 ∩ f ⁻¹' S :=
        firstEnterTime_mem hS_cpt.isClosed hf.2.continuousOn hne
      let p : Plane := f t₀
      have hat₀ : 0 < t₀ := by
        refine lt_of_le_of_ne ht₀.1.1 fun h0 ↦ hu_not ?_
        have hup : u = p := by rw [← hJoin.2.1, h0]
        rw [hup]
        exact (convex_ball y r).segment_subset (Metric.mem_ball_self hr) hzB ht₀.2
      have hsub_arc : IsPLArc f 0 t₀ := isPLArc_restrict_Icc hf le_rfl hat₀ ht₀.1.2
      let g₁ : ℝ → Plane := reparam f 0 t₀ 0 1
      have hg₁_arc : IsPLArc g₁ 0 1 :=
        ⟨hsub_arc.1.reparam zero_lt_one, hsub_arc.2.reparam zero_lt_one⟩
      have hg₁_img : intervalImage g₁ 0 1 = intervalImage f 0 t₀ :=
        intervalImage_reparam f hat₀ zero_lt_one
      have hg₁_join : JoinsIn g₁ 0 1 u p X := by
        refine ⟨zero_lt_one, ?_, ?_, ?_⟩
        · change reparam f 0 t₀ 0 1 0 = u
          rw [reparam_left, hJoin.2.1]
        · change reparam f 0 t₀ 0 1 1 = p
          rw [reparam_right f 0 t₀ 0 zero_lt_one]
        · rw [hg₁_img]
          exact (image_mono (Icc_subset_Icc_right ht₀.1.2)).trans hJoin.2.2.2
      have hpY : p ∈ Y := ⟨hS_sub ht₀.2, Or.inr ⟨g₁, hg₁_arc, hg₁_join⟩⟩
      have hpy : p ≠ y := fun heq ↦ hyY (heq ▸ hpY)
      let g₂ : ℝ → Plane := fun t : ℝ ↦ (1 - t) • p + t • y
      have hg₂_arc : IsPLArc g₂ 0 1 := isPLArc_lineMap hpy
      have hg₂_a : g₂ 0 = p := by simp [g₂]
      have hg₂_b : g₂ 1 = y := by simp [g₂]
      have hg₂_img : intervalImage g₂ 0 1 = segment ℝ p y :=
        intervalImage_lineMap_eq_segment p y
      have hdisj_g : Disjoint (intervalImage g₁ 0 1) (g₂ '' Ioc 0 1) := by
        rw [hg₁_img, disjoint_left]
        rintro q ⟨t, ht, rfl⟩ hqg₂
        have hq_seg : f t ∈ segment ℝ p y :=
          hg₂_img ▸ (image_mono Ioc_subset_Icc_self hqg₂)
        have hq_S : f t ∈ S :=
          (convex_segment y z).segment_subset ht₀.2 (left_mem_segment ℝ y z) hq_seg
        have hq_ne_p : f t ≠ p := by
          obtain ⟨s, hs, heq⟩ := hqg₂
          intro hfp
          have hs0 : s = 0 := hg₂_arc.2.injOn (Ioc_subset_Icc_self hs)
            (left_mem_Icc.mpr zero_le_one) (heq.trans (hfp.trans hg₂_a.symm))
          linarith [hs.1]
        have htt₀ : t < t₀ := lt_of_le_of_ne ht.2 fun hteq ↦ hq_ne_p (by rw [hteq])
        have ht_mem : t ∈ Icc 0 1 ∩ f ⁻¹' S := ⟨Icc_subset_Icc_right ht₀.1.2 ht, hq_S⟩
        exact notMem_of_lt_firstEnterTime htt₀ ht_mem
      have hJoin_y : JoinsIn (concat g₁ g₂ 0 1) 0 1 u y X := by
        refine ⟨zero_lt_one, ?_, ?_, ?_⟩
        · rw [concat_left g₁ g₂ zero_le_one, hg₁_join.2.1]
        · rw [concat_right g₁ g₂ zero_lt_one, hg₂_b]
        · rw [intervalImage_concat g₁ g₂ zero_lt_one (hg₁_join.2.2.1.trans hg₂_a.symm), hg₂_img]
          exact union_subset hg₁_join.2.2.2
            (((convex_segment y z).segment_subset ht₀.2 (left_mem_segment ℝ y z)).trans hS_sub)
      exact hyY ⟨hyX, Or.inr ⟨concat g₁ g₂ 0 1,
        ⟨hg₁_arc.1.concat hg₂_arc.1 (hg₁_join.2.2.1.trans hg₂_a.symm),
         hg₁_arc.2.concat hg₂_arc.2 (hg₁_join.2.2.1.trans hg₂_a.symm) hdisj_g⟩, hJoin_y⟩⟩
  have hcov : X ⊆ Y ∪ Z := fun x hx ↦ by
    by_cases hxY : x ∈ Y
    · exact Or.inl hxY
    · exact Or.inr ⟨hx, hxY⟩
  have hdisj : Disjoint (Y ∩ X) (Z ∩ X) := by
    rw [disjoint_left]
    rintro x ⟨hxY, -⟩ ⟨⟨_, hx_not⟩, -⟩
    exact hx_not hxY
  exact (exists_cuts_iff_not_isPreconnected X).mp
    ⟨Y, Z, hYo, hZo, hcov, ⟨u, huY, hu⟩, ⟨v, hvZ, hv⟩, hdisj⟩ hXc.isPreconnected

/-! ### Coordinate Extrema, Circuit Splitting, Horizontal Lines, and Bridging Subintervals -/

/-- Every nonempty compact subset of `Plane` attains maximum and minimum $x$- and
$y$-coordinates. -/
theorem exists_extremal_coords_of_isCompact {X : Set Plane} (hXc : IsCompact X)
    (hne : X.Nonempty) :
    ∃ u v r s : Plane, u ∈ X ∧ v ∈ X ∧ r ∈ X ∧ s ∈ X ∧
      (∀ z ∈ X, coordX z ≤ coordX u) ∧
      (∀ z ∈ X, coordX v ≤ coordX z) ∧
      (∀ z ∈ X, coordY z ≤ coordY r) ∧
      (∀ z ∈ X, coordY s ≤ coordY z) := by
  obtain ⟨u, hu, huMax⟩ := hXc.exists_isMaxOn hne continuous_coordX.continuousOn
  obtain ⟨v, hv, hvMin⟩ := hXc.exists_isMinOn hne continuous_coordX.continuousOn
  obtain ⟨r, hr, hrMax⟩ := hXc.exists_isMaxOn hne continuous_coordY.continuousOn
  obtain ⟨s, hs, hsMin⟩ := hXc.exists_isMinOn hne continuous_coordY.continuousOn
  exact ⟨u, v, r, s, hu, hv, hr, hs, huMax, hvMin, hrMax, hsMin⟩

private lemma exists_lt_of_circuit_coord {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b)
    {φ ψ : Plane → ℝ} (hψ : Continuous ψ)
    (hinj : ∀ p q : Plane, φ p = φ q → ψ p = ψ q → p = q) :
    ∃ u ∈ intervalImage f a b, ∃ v ∈ intervalImage f a b, φ u < φ v := by
  by_contra hnot
  have hconst : ∀ t ∈ Icc a b, φ (f t) = φ (f a) := by
    intro t ht
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      exact hnot ⟨f a, ⟨a, left_mem_Icc.mpr hf.lt.le, rfl⟩, f t, ⟨t, ht, rfl⟩, hlt⟩
    · by_contra! hlt
      exact hnot ⟨f t, ⟨t, ht, rfl⟩, f a, ⟨a, left_mem_Icc.mpr hf.lt.le, rfl⟩, hlt⟩
  let m : ℝ := (a + b) / 2
  have ham : a < m := left_lt_add_div_two.mpr hf.lt
  have hmb : m < b := add_div_two_lt_right.mpr hf.lt
  have hfm_ne : f m ≠ f a := by
    intro heq
    have hpair := (hf.2.2 m ⟨ham.le, hmb.le⟩ a (left_mem_Icc.mpr hf.lt.le) ham.ne').mp heq
    have hb_mem : b ∈ ({m, a} : Set ℝ) := by rw [hpair]; exact mem_insert_of_mem a rfl
    rcases hb_mem with hbm | hba
    · exact hmb.ne hbm.symm
    · exact hf.lt.ne hba.symm
  have hψ_ne : ψ (f m) ≠ ψ (f a) :=
    fun heq ↦ hfm_ne (hinj (f m) (f a) (hconst m ⟨ham.le, hmb.le⟩) heq)
  let g : ℝ → ℝ := ψ ∘ f
  have hg : ContinuousOn g (Icc a b) := hψ.comp_continuousOn hf.continuousOn
  have hgb : g b = g a := congrArg ψ hf.isClosedCurve.symm
  have hpair_eq : ∃ t₁ ∈ Ioo a m, ∃ t₂ ∈ Ioo m b, g t₁ = g t₂ := by
    rcases lt_or_gt_of_ne hψ_ne with hlt | hgt
    · let y₀ : ℝ := (g m + g a) / 2
      have hy₀_am : y₀ ∈ Ioo (g m) (g a) :=
        ⟨left_lt_add_div_two.mpr hlt, add_div_two_lt_right.mpr hlt⟩
      have hy₀_mb : y₀ ∈ Ioo (g m) (g b) := hgb ▸ hy₀_am
      obtain ⟨t₁, ht₁, hgt₁⟩ :=
        intermediate_value_Ioo' ham.le (hg.mono (Icc_subset_Icc_right hmb.le)) hy₀_am
      obtain ⟨t₂, ht₂, hgt₂⟩ :=
        intermediate_value_Ioo hmb.le (hg.mono (Icc_subset_Icc_left ham.le)) hy₀_mb
      exact ⟨t₁, ht₁, t₂, ht₂, hgt₁.trans hgt₂.symm⟩
    · let y₀ : ℝ := (g a + g m) / 2
      have hy₀_am : y₀ ∈ Ioo (g a) (g m) :=
        ⟨left_lt_add_div_two.mpr hgt, add_div_two_lt_right.mpr hgt⟩
      have hy₀_mb : y₀ ∈ Ioo (g b) (g m) := hgb ▸ hy₀_am
      obtain ⟨t₁, ht₁, hgt₁⟩ :=
        intermediate_value_Ioo ham.le (hg.mono (Icc_subset_Icc_right hmb.le)) hy₀_am
      obtain ⟨t₂, ht₂, hgt₂⟩ :=
        intermediate_value_Ioo' hmb.le (hg.mono (Icc_subset_Icc_left ham.le)) hy₀_mb
      exact ⟨t₁, ht₁, t₂, ht₂, hgt₁.trans hgt₂.symm⟩
  obtain ⟨t₁, ht₁, t₂, ht₂, hgt⟩ := hpair_eq
  have ht₁_ab : t₁ ∈ Icc a b := ⟨ht₁.1.le, (ht₁.2.trans hmb).le⟩
  have ht₂_ab : t₂ ∈ Icc a b := ⟨(ham.trans ht₂.1).le, ht₂.2.le⟩
  have ht₁₂ : t₁ < t₂ := ht₁.2.trans ht₂.1
  have hft_eq : f t₁ = f t₂ :=
    hinj (f t₁) (f t₂) ((hconst t₁ ht₁_ab).trans (hconst t₂ ht₂_ab).symm) hgt
  have hpair := (hf.2.2 t₁ ht₁_ab t₂ ht₂_ab ht₁₂.ne).mp hft_eq
  have ha_mem : a ∈ ({t₁, t₂} : Set ℝ) := by rw [hpair]; exact mem_insert a {b}
  rcases ha_mem with rfl | rfl
  · exact ht₁.1.false
  · exact (ham.trans ht₂.1).false

/-- Every circuit in `Plane` contains points with strictly different $x$-coordinates and points
with strictly different $y$-coordinates. -/
theorem exists_strict_coords_intervalImage_circuit {f : ℝ → Plane} {a b : ℝ}
    (hf : IsCircuit f a b) :
    ∃ u v r s : Plane,
      u ∈ intervalImage f a b ∧ v ∈ intervalImage f a b ∧
      r ∈ intervalImage f a b ∧ s ∈ intervalImage f a b ∧
      coordX u < coordX v ∧ coordY r < coordY s := by
  obtain ⟨u, hu, v, hv, huv⟩ := exists_lt_of_circuit_coord hf continuous_coordY
    fun _ _ hx hy ↦ plane_ext hx hy
  obtain ⟨r, hr, s, hs, hrs⟩ := exists_lt_of_circuit_coord hf continuous_coordX
    fun _ _ hy hx ↦ plane_ext hx hy
  exact ⟨u, v, r, s, hu, hv, hr, hs, huv, hrs⟩

private lemma IsCircuit.isArc_Icc {f : ℝ → Plane} {a b c d : ℝ} (hf : IsCircuit f a b)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hne : ¬ (c = a ∧ d = b)) :
    IsArc f c d := by
  refine ⟨hcd, hf.continuousOn.mono (Icc_subset_Icc hac hdb), fun x hx y hy hxy ↦ ?_⟩
  by_contra hne_xy
  have hpair :=
    (hf.2.2 x (Icc_subset_Icc hac hdb hx) y (Icc_subset_Icc hac hdb hy) hne_xy).mp hxy
  have ha_mem : a ∈ ({x, y} : Set ℝ) := by rw [hpair]; exact mem_insert a {b}
  have hb_mem : b ∈ ({x, y} : Set ℝ) := by rw [hpair]; exact mem_insert_of_mem a rfl
  rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
  · exact hf.lt.ne rfl
  · exact hne ⟨le_antisymm hx.1 hac, le_antisymm hdb hy.2⟩
  · exact hne ⟨le_antisymm hy.1 hac, le_antisymm hdb hx.2⟩
  · exact hf.lt.ne rfl

private lemma image_reparam_Ioc {X : Type*} (f : ℝ → X) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    reparam f a b c d '' Ioc c d = f '' Ioc a b := by
  ext y
  simp only [mem_image, mem_Ioc, reparam_apply]
  have hcd0 : (0 : ℝ) < d - c := sub_pos.mpr hcd
  have hab0 : (0 : ℝ) < b - a := sub_pos.mpr hab
  constructor
  · rintro ⟨x, ⟨hcx, hxd⟩, rfl⟩
    refine ⟨(b - a) / (d - c) * (x - c) + a, ⟨?_, ?_⟩, rfl⟩
    · exact lt_add_of_pos_left a (mul_pos (div_pos hab0 hcd0) (sub_pos.mpr hcx))
    · have hle : (b - a) / (d - c) * (x - c) ≤ b - a := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hcd0]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hxd c) hab0.le
      linarith
  · rintro ⟨t, ⟨hat, htb⟩, rfl⟩
    refine ⟨(d - c) / (b - a) * (t - a) + c, ⟨?_, ?_⟩, ?_⟩
    · exact lt_add_of_pos_left c (mul_pos (div_pos hcd0 hab0) (sub_pos.mpr hat))
    · have hle : (d - c) / (b - a) * (t - a) ≤ d - c := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hab0]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right htb a) hcd0.le
      linarith
    · congr 1
      field_simp [hab0.ne', hcd0.ne']
      ring

private lemma exists_arcs_join_circuit_of_lt {f : ℝ → Plane} {a b t₁ t₂ : ℝ}
    (hf : IsCircuit f a b) (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b)
    (hlt : t₁ < t₂) (hne : f t₁ ≠ f t₂) :
    ∃ g h : ℝ → Plane, IsArc g a b ∧ IsArc h a b ∧
      Disjoint (openImage g a b) (openImage h a b) ∧
      intervalImage g a b ∪ intervalImage h a b = intervalImage f a b ∧
      JoinsIn g a b (f t₁) (f t₂) (intervalImage f a b) ∧
      JoinsIn h a b (f t₁) (f t₂) (intervalImage f a b) := by
  rcases eq_or_lt_of_le ht₁.1 with ht₁a | hat₁ <;>
    rcases eq_or_lt_of_le ht₂.2 with ht₂b_eq | ht₂b
  · exact absurd (by rw [← ht₁a, ht₂b_eq, hf.isClosedCurve]) hne
  · subst ht₁a
    let g : ℝ → Plane := reparam f a t₂ a b
    let h : ℝ → Plane := reverseCurve (reparam f t₂ b a b) a b
    have hg_arc : IsArc g a b :=
      (hf.isArc_Icc le_rfl hlt ht₂b.le fun hpair ↦ ht₂b.ne hpair.2).reparam hf.lt
    have hh_arc : IsArc h a b :=
      (hf.isArc_Icc hlt.le ht₂b le_rfl fun hpair ↦ hlt.ne' hpair.1).reparam hf.lt |>.reverseCurve
    have hg_img : intervalImage g a b = f '' Icc a t₂ :=
      intervalImage_reparam f hlt hf.lt
    have hh_img : intervalImage h a b = f '' Icc t₂ b := by
      change intervalImage (reverseCurve (reparam f t₂ b a b) a b) a b = f '' Icc t₂ b
      rw [intervalImage_reverseCurve, intervalImage_reparam f ht₂b hf.lt, intervalImage_def]
    have hg_open : openImage g a b = f '' Ioo a t₂ := openImage_reparam f hlt hf.lt
    have hh_open : openImage h a b = f '' Ioo t₂ b := by
      change openImage (reverseCurve (reparam f t₂ b a b) a b) a b = f '' Ioo t₂ b
      rw [openImage_reverseCurve, openImage_reparam f ht₂b hf.lt, openImage_def]
    have hdisj : Disjoint (openImage g a b) (openImage h a b) := by
      rw [hg_open, hh_open, disjoint_left]
      rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      have hxy : x = y := hf.injOn_Ico
        ⟨hx.1.le, hx.2.trans ht₂b⟩ ⟨(hlt.trans hy.1).le, hy.2⟩ heq.symm
      linarith [hx.2, hy.1]
    have hunion : intervalImage g a b ∪ intervalImage h a b = intervalImage f a b := by
      rw [hg_img, hh_img, ← image_union, Icc_union_Icc_eq_Icc hlt.le ht₂b.le]
      rfl
    have hg_join : JoinsIn g a b (f a) (f t₂) (intervalImage f a b) :=
      ⟨hf.lt, reparam_left f a t₂ a b, reparam_right f a t₂ a hf.lt,
        hunion ▸ subset_union_left⟩
    have hh_join : JoinsIn h a b (f a) (f t₂) (intervalImage f a b) := by
      refine ⟨hf.lt, ?_, ?_, hunion ▸ subset_union_right⟩
      · change reverseCurve (reparam f t₂ b a b) a b a = f a
        rw [reverseCurve_left, reparam_right f t₂ b a hf.lt, hf.isClosedCurve]
      · change reverseCurve (reparam f t₂ b a b) a b b = f t₂
        rw [reverseCurve_right, reparam_left]
    exact ⟨g, h, hg_arc, hh_arc, hdisj, hunion, hg_join, hh_join⟩
  · subst ht₂b_eq
    let g : ℝ → Plane := reparam f t₁ t₂ a t₂
    let h : ℝ → Plane := reverseCurve (reparam f a t₁ a t₂) a t₂
    have hg_arc : IsArc g a t₂ :=
      (hf.isArc_Icc hat₁.le hlt le_rfl fun hpair ↦ hat₁.ne' hpair.1).reparam hf.lt
    have hh_arc : IsArc h a t₂ :=
      (hf.isArc_Icc le_rfl hat₁ hlt.le fun hpair ↦ hlt.ne hpair.2).reparam hf.lt |>.reverseCurve
    have hg_img : intervalImage g a t₂ = f '' Icc t₁ t₂ :=
      intervalImage_reparam f hlt hf.lt
    have hh_img : intervalImage h a t₂ = f '' Icc a t₁ := by
      change intervalImage (reverseCurve (reparam f a t₁ a t₂) a t₂) a t₂ = f '' Icc a t₁
      rw [intervalImage_reverseCurve, intervalImage_reparam f hat₁ hf.lt, intervalImage_def]
    have hg_open : openImage g a t₂ = f '' Ioo t₁ t₂ := openImage_reparam f hlt hf.lt
    have hh_open : openImage h a t₂ = f '' Ioo a t₁ := by
      change openImage (reverseCurve (reparam f a t₁ a t₂) a t₂) a t₂ = f '' Ioo a t₁
      rw [openImage_reverseCurve, openImage_reparam f hat₁ hf.lt, openImage_def]
    have hdisj : Disjoint (openImage g a t₂) (openImage h a t₂) := by
      rw [hg_open, hh_open, disjoint_left]
      rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      have hxy : x = y := hf.injOn_Ico
        ⟨(hat₁.trans hx.1).le, hx.2⟩ ⟨hy.1.le, hy.2.trans hlt⟩ heq.symm
      linarith [hx.1, hy.2]
    have hunion : intervalImage g a t₂ ∪ intervalImage h a t₂ = intervalImage f a t₂ := by
      rw [hg_img, hh_img, ← image_union, union_comm, Icc_union_Icc_eq_Icc hat₁.le hlt.le]
      rfl
    have hg_join : JoinsIn g a t₂ (f t₁) (f t₂) (intervalImage f a t₂) :=
      ⟨hf.lt, reparam_left f t₁ t₂ a t₂, reparam_right f t₁ t₂ a hf.lt,
        hunion ▸ subset_union_left⟩
    have hh_join : JoinsIn h a t₂ (f t₁) (f t₂) (intervalImage f a t₂) := by
      refine ⟨hf.lt, ?_, ?_, hunion ▸ subset_union_right⟩
      · change reverseCurve (reparam f a t₁ a t₂) a t₂ a = f t₁
        rw [reverseCurve_left, reparam_right f a t₁ a hf.lt]
      · change reverseCurve (reparam f a t₁ a t₂) a t₂ t₂ = f t₂
        rw [reverseCurve_right, reparam_left, hf.isClosedCurve]
    exact ⟨g, h, hg_arc, hh_arc, hdisj, hunion, hg_join, hh_join⟩
  · let g : ℝ → Plane := reparam f t₁ t₂ a b
    let p₁ : ℝ → Plane := reparam f t₂ b a b
    let p₂ : ℝ → Plane := reparam f a t₁ a b
    have hg_arc : IsArc g a b :=
      (hf.isArc_Icc hat₁.le hlt ht₂b.le fun hpair ↦ hat₁.ne' hpair.1).reparam hf.lt
    have hp₁_arc : IsArc p₁ a b :=
      (hf.isArc_Icc (hat₁.trans hlt).le ht₂b le_rfl
        fun hpair ↦ (hat₁.trans hlt).ne' hpair.1).reparam hf.lt
    have hp₂_arc : IsArc p₂ a b :=
      (hf.isArc_Icc le_rfl hat₁ (hlt.trans ht₂b).le
        fun hpair ↦ (hlt.trans ht₂b).ne hpair.2).reparam hf.lt
    have hp₁₂ : p₁ b = p₂ a := by
      change reparam f t₂ b a b b = reparam f a t₁ a b a
      rw [reparam_right f t₂ b a hf.lt, reparam_left, hf.isClosedCurve]
    have hdisj_p : Disjoint (intervalImage p₁ a b) (p₂ '' Ioc a b) := by
      rw [intervalImage_reparam f ht₂b hf.lt, image_reparam_Ioc f hat₁ hf.lt, disjoint_left]
      rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      have hy_Ioo : y ∈ Ioo a b := ⟨hy.1, hy.2.trans_lt (hlt.trans ht₂b)⟩
      rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact hf.notMem_openImage_endpoint ⟨y, hy_Ioo, heq.trans hf.isClosedCurve.symm⟩
      · have hxy : x = y := hf.injOn_Ico
          ⟨(hat₁.trans (hlt.trans_le hx.1)).le, hxb⟩ ⟨hy_Ioo.1.le, hy_Ioo.2⟩ heq.symm
        linarith [hx.1, hy.2]
    let q : ℝ → Plane := concat p₁ p₂ a b
    let h : ℝ → Plane := reverseCurve q a b
    have hq_arc : IsArc q a b := hp₁_arc.concat hp₂_arc hp₁₂ hdisj_p
    have hh_arc : IsArc h a b := hq_arc.reverseCurve
    have hg_img : intervalImage g a b = f '' Icc t₁ t₂ :=
      intervalImage_reparam f hlt hf.lt
    have hh_img : intervalImage h a b = f '' Icc t₂ b ∪ f '' Icc a t₁ := by
      change intervalImage (reverseCurve (concat p₁ p₂ a b) a b) a b =
        f '' Icc t₂ b ∪ f '' Icc a t₁
      rw [intervalImage_reverseCurve, intervalImage_concat p₁ p₂ hf.lt hp₁₂,
        intervalImage_reparam f ht₂b hf.lt, intervalImage_reparam f hat₁ hf.lt,
        intervalImage_def, intervalImage_def]
    have hg_open : openImage g a b = f '' Ioo t₁ t₂ := openImage_reparam f hlt hf.lt
    have hh_open : openImage h a b = f '' Ioo t₂ b ∪ {f b} ∪ f '' Ioo a t₁ := by
      change openImage (reverseCurve (concat p₁ p₂ a b) a b) a b =
        f '' Ioo t₂ b ∪ {f b} ∪ f '' Ioo a t₁
      rw [openImage_reverseCurve, openImage_concat p₁ p₂ hf.lt,
        openImage_reparam f ht₂b hf.lt, openImage_reparam f hat₁ hf.lt,
        openImage_def, openImage_def]
      have hp₁b : p₁ b = f b := reparam_right f t₂ b a hf.lt
      rw [hp₁b]
    have hdisj : Disjoint (openImage g a b) (openImage h a b) := by
      rw [hg_open, hh_open, disjoint_left]
      rintro z ⟨x, hx, rfl⟩ ((⟨y, hy, heq⟩ | heq) | ⟨y, hy, heq⟩)
      · have hxy : x = y := hf.injOn_Ico
          ⟨(hat₁.trans hx.1).le, hx.2.trans ht₂b⟩ ⟨(hat₁.trans (hlt.trans hy.1)).le, hy.2⟩
          heq.symm
        linarith [hx.2, hy.1]
      · exact hf.notMem_openImage_endpoint
          ⟨x, ⟨hat₁.trans hx.1, hx.2.trans ht₂b⟩, heq.trans hf.isClosedCurve.symm⟩
      · have hxy : x = y := hf.injOn_Ico
          ⟨(hat₁.trans hx.1).le, hx.2.trans ht₂b⟩ ⟨hy.1.le, hy.2.trans (hlt.trans ht₂b)⟩
          heq.symm
        linarith [hx.1, hy.2]
    have hunion : intervalImage g a b ∪ intervalImage h a b = intervalImage f a b := by
      rw [hg_img, hh_img, ← image_union, ← image_union]
      congr 1
      ext s
      simp only [mem_union, mem_Icc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      · rintro ⟨has, hsb⟩
        rcases le_or_gt s t₁ with hst₁ | ht₁s
        · exact Or.inr (Or.inr ⟨has, hst₁⟩)
        · rcases le_or_gt s t₂ with hst₂ | ht₂s
          · exact Or.inl ⟨ht₁s.le, hst₂⟩
          · exact Or.inr (Or.inl ⟨ht₂s.le, hsb⟩)
    have hg_join : JoinsIn g a b (f t₁) (f t₂) (intervalImage f a b) :=
      ⟨hf.lt, reparam_left f t₁ t₂ a b, reparam_right f t₁ t₂ a hf.lt,
        hunion ▸ subset_union_left⟩
    have hh_join : JoinsIn h a b (f t₁) (f t₂) (intervalImage f a b) := by
      refine ⟨hf.lt, ?_, ?_, hunion ▸ subset_union_right⟩
      · change reverseCurve (concat p₁ p₂ a b) a b a = f t₁
        rw [reverseCurve_left, concat_right p₁ p₂ hf.lt]
        exact reparam_right f a t₁ a hf.lt
      · change reverseCurve (concat p₁ p₂ a b) a b b = f t₂
        rw [reverseCurve_right, concat_left p₁ p₂ hf.lt.le]
        exact reparam_left f t₂ b a b
    exact ⟨g, h, hg_arc, hh_arc, hdisj, hunion, hg_join, hh_join⟩

/-- Given a circuit $f$ on $[a, b]$ and two distinct points $u, v \in f[[a, b]]$, there exist two
arcs $g, h$ on $[a, b]$ joining $u$ to $v$ inside $f[[a, b]]$ with disjoint open interiors
covering $f[[a, b]]$. -/
theorem exists_arcs_join_circuit {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b)
    {u v : Plane} (hu : u ∈ intervalImage f a b) (hv : v ∈ intervalImage f a b)
    (huv : u ≠ v) :
    ∃ g h : ℝ → Plane, IsArc g a b ∧ IsArc h a b ∧
      Disjoint (openImage g a b) (openImage h a b) ∧
      intervalImage g a b ∪ intervalImage h a b = intervalImage f a b ∧
      JoinsIn g a b u v (intervalImage f a b) ∧
      JoinsIn h a b u v (intervalImage f a b) := by
  obtain ⟨t₁, ht₁, rfl⟩ := hu
  obtain ⟨t₂, ht₂, rfl⟩ := hv
  have ht₁₂ : t₁ ≠ t₂ := fun heq ↦ huv (by rw [heq])
  rcases lt_or_gt_of_ne ht₁₂ with hlt | hgt
  · exact exists_arcs_join_circuit_of_lt hf ht₁ ht₂ hlt huv
  · obtain ⟨g, h, hg, hh, hdisj, hunion, hJg, hJh⟩ :=
      exists_arcs_join_circuit_of_lt hf ht₂ ht₁ hgt huv.symm
    refine ⟨reverseCurve g a b, reverseCurve h a b, hg.reverseCurve, hh.reverseCurve, ?_, ?_,
      ?_, ?_⟩
    · rwa [openImage_reverseCurve, openImage_reverseCurve]
    · rwa [intervalImage_reverseCurve, intervalImage_reverseCurve]
    · refine ⟨hf.lt, ?_, ?_, ?_⟩
      · rw [reverseCurve_left, hJg.2.2.1]
      · rw [reverseCurve_right, hJg.2.1]
      · rw [intervalImage_reverseCurve]
        exact hJg.2.2.2
    · refine ⟨hf.lt, ?_, ?_, ?_⟩
      · rw [reverseCurve_left, hJh.2.2.1]
      · rw [reverseCurve_right, hJh.2.1]
      · rw [intervalImage_reverseCurve]
        exact hJh.2.2.2

/-- Given a circuit $f$ on $[a, b]$ and two distinct points $u, v \in f[[a, b]]$, there exist two
arcs $g, h$ on $[a, b]$ with disjoint open interiors such that $g[[a, b]] \cup h[[a, b]] =
f[[a, b]]$ and $\mathrm{ep}(g) = \mathrm{ep}(h) = \{u, v\}$. -/
theorem exists_arcs_partition_circuit {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b)
    {u v : Plane} (hu : u ∈ intervalImage f a b) (hv : v ∈ intervalImage f a b)
    (huv : u ≠ v) :
    ∃ g h : ℝ → Plane, IsArc g a b ∧ IsArc h a b ∧
      Disjoint (openImage g a b) (openImage h a b) ∧
      intervalImage g a b ∪ intervalImage h a b = intervalImage f a b ∧
      endpoints g a b = {u, v} ∧ endpoints h a b = {u, v} := by
  obtain ⟨g, h, hg, hh, hdisj, hunion, hJg, hJh⟩ := exists_arcs_join_circuit hf hu hv huv
  exact ⟨g, h, hg, hh, hdisj, hunion,
    by rw [endpoints_def, hJg.2.1, hJg.2.2.1], by rw [endpoints_def, hJh.2.1, hJh.2.2.1]⟩

/-- A continuous curve $f$ on $[a, b]$ with $f(a)_y < f(b)_y$ intersects every horizontal line
$y = y_0$ with $f(a)_y < y_0 < f(b)_y$ at some parameter $t \in (a, b)$. -/
theorem exists_mem_horizontalLine_intervalImage {f : ℝ → Plane} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hy : coordY (f a) < coordY (f b))
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo (coordY (f a)) (coordY (f b))) :
    ∃ t ∈ Ioo a b, coordY (f t) = y₀ := by
  have hab' : a < b := lt_of_le_of_ne hab fun h ↦ hy.ne (by rw [h])
  exact intermediate_value_Ioo hab'.le (continuous_coordY.comp_continuousOn hf) hy₀

private lemma exists_subinterval_disjoint_open_of_lt {c d a b : ℝ} {A B : Set ℝ}
    (hAsub : A ⊆ Icc c d) (hBsub : B ⊆ Icc c d) (hAc : IsClosed A) (hBc : IsClosed B)
    (hdisj : Disjoint A B) (haA : a ∈ A) (hbB : b ∈ B) (hab : a < b) :
    ∃ x y : ℝ, x < y ∧ Icc x y ⊆ Icc c d ∧ x ∈ A ∧ y ∈ B ∧ Disjoint (Ioo x y) (A ∪ B) := by
  let S₁ : Set ℝ := Icc a b ∩ A
  have hS₁_cpt : IsCompact S₁ :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter hAc) inter_subset_left
  have hS₁_ne : S₁.Nonempty := ⟨a, left_mem_Icc.mpr hab.le, haA⟩
  let x : ℝ := sSup S₁
  have hxS₁ : x ∈ S₁ := hS₁_cpt.sSup_mem hS₁_ne
  have hxb : x < b := lt_of_le_of_ne hxS₁.1.2 fun h ↦
    Set.disjoint_left.mp hdisj (h ▸ hxS₁.2) hbB
  let S₂ : Set ℝ := Icc x b ∩ B
  have hS₂_cpt : IsCompact S₂ :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter hBc) inter_subset_left
  have hS₂_ne : S₂.Nonempty := ⟨b, right_mem_Icc.mpr hxb.le, hbB⟩
  let y : ℝ := sInf S₂
  have hyS₂ : y ∈ S₂ := hS₂_cpt.sInf_mem hS₂_ne
  have hxy : x < y := lt_of_le_of_ne hyS₂.1.1 fun h ↦
    Set.disjoint_left.mp hdisj hxS₁.2 (h ▸ hyS₂.2)
  refine ⟨x, y, hxy, Icc_subset_Icc (hAsub hxS₁.2).1 (hBsub hyS₂.2).2, hxS₁.2, hyS₂.2, ?_⟩
  rw [disjoint_left]
  rintro t ⟨hxt, hty⟩ (htA | htB)
  · have htS₁ : t ∈ S₁ := ⟨⟨hxS₁.1.1.trans hxt.le, (hty.trans_le hyS₂.1.2).le⟩, htA⟩
    exact not_le.mpr hxt (le_csSup hS₁_cpt.bddAbove htS₁)
  · have htS₂ : t ∈ S₂ := ⟨⟨hxt.le, (hty.trans_le hyS₂.1.2).le⟩, htB⟩
    exact not_le.mpr hty (csInf_le hS₂_cpt.bddBelow htS₂)

/-- Given two disjoint nonempty closed subsets $A, B \subseteq [c, d]$, there exists a subinterval
$[x, y] \subseteq [c, d]$ with one endpoint in $A$, the other in $B$, and $(x, y) \cap (A \cup B) =
\emptyset$. -/
theorem exists_subinterval_disjoint_open_of_isClosed {c d : ℝ} {A B : Set ℝ}
    (hAsub : A ⊆ Icc c d) (hBsub : B ⊆ Icc c d) (hAc : IsClosed A) (hBc : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B) :
    ∃ x y : ℝ, x < y ∧ Icc x y ⊆ Icc c d ∧
      ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) ∧ Disjoint (Ioo x y) (A ∪ B) := by
  obtain ⟨a, haA⟩ := hAne
  obtain ⟨b, hbB⟩ := hBne
  have hab : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj (h ▸ haA) hbB
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨x, y, hxy, hsub, hxA, hyB, hdisj_ioo⟩ :=
      exists_subinterval_disjoint_open_of_lt hAsub hBsub hAc hBc hdisj haA hbB hlt
    exact ⟨x, y, hxy, hsub, Or.inl ⟨hxA, hyB⟩, hdisj_ioo⟩
  · obtain ⟨x, y, hxy, hsub, hxB, hyA, hdisj_ioo⟩ :=
      exists_subinterval_disjoint_open_of_lt hBsub hAsub hBc hAc hdisj.symm hbB haA hgt
    exact ⟨x, y, hxy, hsub, Or.inr ⟨hxB, hyA⟩, union_comm B A ▸ hdisj_ioo⟩

end Papers.arxiv_2604_04296
