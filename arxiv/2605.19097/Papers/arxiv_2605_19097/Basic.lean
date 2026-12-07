module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, "Some topological
   properties and bi-Lipschitz equivalence of graph-directed attractors", arXiv:2605.19097,
   https://arxiv.org/abs/2605.19097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.MetricGraphDirected
public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import PaperLib.Topology.MetricSpace.LipschitzDistortion
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Section 1 Foundations of Graph-Directed Iterated Function Systems

Formalization of Section 1 (`main.tex` lines 118–296) of Subhash
Chandra, *Some topological properties and bi-Lipschitz equivalence of graph-directed attractors*
(`arXiv:2605.19097v2`):
- `GraphDirectedIFS`, `GraphDirectedIFS.attractor`, Eq. `(1.1)`, and `gdSet`.
- `gdWordsBetween`, `IsStronglyConnected`, `InfiniteGDPath`, `InfiniteGDPath.prefix`,
  `GraphDirectedIFS.codingLimit`, seed-point independence, `codingLimit_mem_attractor`, and
  `exists_infiniteGDPath_codingLimit_eq`.
- `GraphDirectedIFS.SatisfiesSSC`, `GraphDirectedIFS.SatisfiesOSC`,
  `GraphDirectedIFS.attractor_subset_closure_openSet`,
  `GraphDirectedIFS.SatisfiesSSC.satisfiesOSC`, `GraphDirectedIFS.IsBiLipschitzGDIFS`, and
  `GraphDirectedIFS.SatisfiesBDP`.
- `planarIsometry`, `planarEquiv`, `HasHole`, and `HasInteriorHole`.
- `remark_1_1`, `lemma_1_1_a` and `lemma_1_1_b`, and
  `lemma_1_2` (Lemma 1.3 in `main.tex`, repaired with `IsBiLipschitzGDIFS`).
-/

public section

open Dynamics Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_19097

/-! ### Graph-Directed Iterated Function Systems and Attractors -/

/-- A graph-directed iterated function system (GDIFS)
$\mathcal{S} = (G(V, \Gamma), (S_e)_{e \in \Gamma})$ in $\mathbb{R}^d$, where every vertex has at
least one outgoing edge and each edge map $S_e$ is a contraction with ratio $r_e \in (0, 1)$. -/
structure GraphDirectedIFS (V Gamma : Type*) [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] (d : ℕ) where
  /-- Initial vertex map $I : \Gamma \to V$. -/
  I : Gamma → V
  /-- Terminal vertex map $T : \Gamma \to V$. -/
  T : Gamma → V
  /-- Contraction mapping $S_e : \mathbb{R}^d \to \mathbb{R}^d$ associated with each edge $e$. -/
  S : Gamma → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Contraction ratio $r_e \in (0, 1)$ associated with each edge $e$. -/
  r : Gamma → ℝ
  /-- Every vertex $i \in V$ has at least one outgoing edge in $\Gamma(i)$. -/
  edgesFrom_nonempty : ∀ i : V, (gdEdgesFrom I i).Nonempty
  /-- Positivity of edge contraction ratios. -/
  r_pos : ∀ e : Gamma, 0 < r e
  /-- Strict contractivity of edge contraction ratios. -/
  r_lt_one : ∀ e : Gamma, r e < 1
  /-- Each edge map $S_e$ is `Real.toNNReal (r e)`-Lipschitz. -/
  lipschitzWith : ∀ e : Gamma, LipschitzWith (Real.toNNReal (r e)) (S e)

namespace GraphDirectedIFS

variable {V Gamma : Type*} [Fintype V] [DecidableEq V] [Fintype Gamma] [DecidableEq Gamma]
  {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)

/-- Maximum edge contraction ratio $\max_{e \in \Gamma} r_e \in [0, 1)$. -/
def maxRatio : ℝ≥0 :=
  Finset.univ.sup fun e : Gamma ↦ Real.toNNReal (𝒢.r e)

theorem r_le_maxRatio (e : Gamma) : Real.toNNReal (𝒢.r e) ≤ 𝒢.maxRatio :=
  Finset.le_sup (f := fun e' : Gamma ↦ Real.toNNReal (𝒢.r e')) (Finset.mem_univ e)

theorem maxRatio_lt_one : 𝒢.maxRatio < 1 :=
  (Finset.sup_lt_iff zero_lt_one).mpr fun e _ ↦ Real.toNNReal_lt_one.mpr (𝒢.r_lt_one e)

theorem lipschitzWith_gdWordMap (w : List Gamma) :
    LipschitzWith (𝒢.maxRatio ^ w.length) (gdWordMap 𝒢.S w) := by
  induction w with
  | nil => simpa using LipschitzWith.id
  | cons e u ih =>
      rw [gdWordMap_cons, List.length_cons, pow_succ']
      exact ((𝒢.lipschitzWith e).weaken (𝒢.r_le_maxRatio e)).comp ih

/-- Mauldin–Williams existence and uniqueness of the nonempty compact attractor family
$(A_i)_{i \in V}$ in $\mathbb{R}^d$. -/
theorem existsUnique_attractor :
    ∃! A : V → Set (EuclideanSpace ℝ (Fin d)), IsMetricGraphDirected 𝒢.I 𝒢.T 𝒢.S 𝒢.r A :=
  existsUnique_gdAttractor 𝒢.edgesFrom_nonempty (fun e ↦ ⟨𝒢.r_pos e, 𝒢.r_lt_one e⟩) 𝒢.lipschitzWith

/-- The unique nonempty compact attractor family $(A_i)_{i \in V}$ of `𝒢` in $\mathbb{R}^d$. -/
noncomputable def attractor : V → Set (EuclideanSpace ℝ (Fin d)) :=
  Classical.choose 𝒢.existsUnique_attractor

theorem isMetricGraphDirected_attractor :
    IsMetricGraphDirected 𝒢.I 𝒢.T 𝒢.S 𝒢.r 𝒢.attractor :=
  (Classical.choose_spec 𝒢.existsUnique_attractor).1

theorem attractor_unique {A : V → Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsMetricGraphDirected 𝒢.I 𝒢.T 𝒢.S 𝒢.r A) : A = 𝒢.attractor :=
  (Classical.choose_spec 𝒢.existsUnique_attractor).2 A hA

theorem attractor_nonempty (i : V) : (𝒢.attractor i).Nonempty :=
  𝒢.isMetricGraphDirected_attractor.nonempty i

theorem isCompact_attractor (i : V) : IsCompact (𝒢.attractor i) :=
  𝒢.isMetricGraphDirected_attractor.isCompact i

theorem attractor_eq_biUnion_edgesFrom (i : V) :
    𝒢.attractor i = ⋃ e ∈ gdEdgesFrom 𝒢.I i, 𝒢.S e '' 𝒢.attractor (𝒢.T e) :=
  𝒢.isMetricGraphDirected_attractor.eq_biUnion i

/-- Attractor invariance equation $A_i = \bigcup_{j \in V} \bigcup_{e \in E_{i,j}} S_e(A_j)$. -/
theorem attractor_eq (i : V) :
    𝒢.attractor i = ⋃ j : V, ⋃ e ∈ gdEdgesBetween 𝒢.I 𝒢.T i j, 𝒢.S e '' 𝒢.attractor j := by
  rw [𝒢.attractor_eq_biUnion_edgesFrom i]
  ext x
  simp only [mem_iUnion, mem_gdEdgesFrom_iff, mem_gdEdgesBetween_iff, exists_prop]
  exact ⟨fun ⟨e, hi, hx⟩ ↦ ⟨𝒢.T e, e, ⟨hi, rfl⟩, hx⟩,
    fun ⟨j, e, ⟨hi, hj⟩, hx⟩ ↦ ⟨e, hi, hj ▸ hx⟩⟩

/-- The graph-directed set $\mathbf{A} = \bigcup_{i \in V} A_i$ (`main.tex` line 130). -/
@[expose] noncomputable def gdSet : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ i : V, 𝒢.attractor i

theorem gdSet_def : 𝒢.gdSet = ⋃ i : V, 𝒢.attractor i := rfl

theorem attractor_subset_gdSet (i : V) : 𝒢.attractor i ⊆ 𝒢.gdSet :=
  subset_iUnion _ i

theorem isCompact_gdSet : IsCompact 𝒢.gdSet :=
  isCompact_iUnion 𝒢.isCompact_attractor

theorem nonempty_gdSet [Nonempty V] : 𝒢.gdSet.Nonempty :=
  let ⟨i⟩ := ‹Nonempty V›
  (𝒢.attractor_nonempty i).mono (𝒢.attractor_subset_gdSet i)

/-- Level-$m$ cell decomposition of $A_i$ (`main.tex` lines 146–150). -/
theorem attractor_eq_iUnion_gdWordsFrom (m : ℕ) (i : V) :
    𝒢.attractor i = ⋃ w ∈ gdWordsFrom 𝒢.I 𝒢.T i m, gdCell 𝒢.T 𝒢.S 𝒢.attractor i w :=
  Dynamics.gdAttractor_eq_iUnion_gdWordsFrom 𝒢.attractor_eq_biUnion_edgesFrom m i

theorem gdCell_subset_attractor {i : V} {w : List Gamma}
    (hw : IsAdmissibleGDFrom 𝒢.I 𝒢.T i w) :
    gdCell 𝒢.T 𝒢.S 𝒢.attractor i w ⊆ 𝒢.attractor i :=
  Dynamics.gdCell_subset_attractor 𝒢.attractor_eq_biUnion_edgesFrom hw

end GraphDirectedIFS

/-! ### Finite Admissible Paths, Strong Connectivity, and Infinite Symbolic Coding -/

section SymbolicCoding

variable {V Gamma : Type*}

/-- The set $E_{i,j}$ of all finite admissible edge words from vertex $i$ to vertex $j$
(`main.tex` lines 133–143). -/
@[expose] def gdWordsBetween (I T : Gamma → V) (i j : V) : Set (List Gamma) :=
  {w : List Gamma | IsAdmissibleGDFrom I T i w ∧ gdPathTerm T i w = j}

theorem gdWordsBetween_def (I T : Gamma → V) (i j : V) :
    gdWordsBetween I T i j = {w : List Gamma | IsAdmissibleGDFrom I T i w ∧ gdPathTerm T i w = j} :=
  rfl

@[simp, grind =]
theorem mem_gdWordsBetween_iff {I T : Gamma → V} {i j : V} {w : List Gamma} :
    w ∈ gdWordsBetween I T i j ↔ IsAdmissibleGDFrom I T i w ∧ gdPathTerm T i w = j :=
  Iff.rfl

/-- A directed graph $(V, \Gamma, I, T)$ is *strongly connected* (`main.tex` lines 174–176) if
every ordered pair of vertices $(i, j)$ is joined by a nonempty finite admissible path. -/
@[expose] def IsStronglyConnected (I T : Gamma → V) : Prop :=
  ∀ i j : V, ∃ w : List Gamma, w ≠ [] ∧ w ∈ gdWordsBetween I T i j

theorem isStronglyConnected_def (I T : Gamma → V) :
    IsStronglyConnected I T =
      (∀ i j : V, ∃ w : List Gamma, w ≠ [] ∧ w ∈ gdWordsBetween I T i j) :=
  rfl

/-- An infinite admissible edge sequence $\sigma = (e_0, e_1, \dots) \in E_i^*$ starting at vertex
$i \in V$ (`main.tex` lines 151–157). -/
@[ext]
structure InfiniteGDPath (I T : Gamma → V) (i : V) where
  /-- Sequence of directed edges `(e₀, e₁, ...)`. -/
  edge : ℕ → Gamma
  /-- The initial edge starts at `i`. -/
  init_zero : I (edge 0) = i
  /-- Consecutive edges compose compatibly. -/
  chain : ∀ m : ℕ, I (edge (m + 1)) = T (edge m)

namespace InfiniteGDPath

variable {I T : Gamma → V} {i : V}

/-- The $m$-th vertex visited along an infinite admissible path (`vertex 0 = i`). -/
@[expose] def vertex (σ : InfiniteGDPath I T i) : ℕ → V
  | 0 => i
  | m + 1 => T (σ.edge m)

@[simp]
theorem vertex_zero (σ : InfiniteGDPath I T i) : σ.vertex 0 = i := rfl

@[simp]
theorem vertex_succ (σ : InfiniteGDPath I T i) (m : ℕ) : σ.vertex (m + 1) = T (σ.edge m) := rfl

theorem init_edge (σ : InfiniteGDPath I T i) : ∀ m : ℕ, I (σ.edge m) = σ.vertex m
  | 0 => σ.init_zero
  | m + 1 => σ.chain m

/-- The finite prefix $[e_0, \dots, e_{m-1}]$ of length $m$ of an infinite admissible path. -/
@[expose] def «prefix» (σ : InfiniteGDPath I T i) (m : ℕ) : List Gamma :=
  (List.range m).map σ.edge

@[simp]
theorem prefix_zero (σ : InfiniteGDPath I T i) : σ.prefix 0 = [] := rfl

@[simp]
theorem prefix_succ (σ : InfiniteGDPath I T i) (m : ℕ) :
    σ.prefix (m + 1) = σ.prefix m ++ [σ.edge m] := by
  simp [InfiniteGDPath.prefix, List.range_succ]

@[simp]
theorem length_prefix (σ : InfiniteGDPath I T i) (m : ℕ) : (σ.prefix m).length = m := by
  simp [InfiniteGDPath.prefix]

@[simp]
theorem gdPathTerm_prefix (σ : InfiniteGDPath I T i) (m : ℕ) :
    gdPathTerm T i (σ.prefix m) = σ.vertex m := by
  induction m with
  | zero => rfl
  | succ m _ => rw [prefix_succ, gdPathTerm_concat]; rfl

theorem isAdmissibleGDFrom_prefix (σ : InfiniteGDPath I T i) (m : ℕ) :
    IsAdmissibleGDFrom I T i (σ.prefix m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
      rw [prefix_succ, isAdmissibleGDFrom_concat, gdPathTerm_prefix]
      exact ⟨ih, σ.init_edge m⟩

theorem prefix_mem_gdWordsFrom (σ : InfiniteGDPath I T i) (m : ℕ) :
    σ.prefix m ∈ gdWordsFrom I T i m :=
  ⟨σ.length_prefix m, σ.isAdmissibleGDFrom_prefix m⟩

end InfiniteGDPath

end SymbolicCoding

namespace GraphDirectedIFS

section CodingLimit

variable {V Gamma : Type*} [Fintype V] [DecidableEq V]
  [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)

private theorem cauchySeq_gdWordMap_prefix {i : V} (σ : InfiniteGDPath 𝒢.I 𝒢.T i)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    CauchySeq (fun m ↦ gdWordMap 𝒢.S (σ.prefix m) x₀) := by
  let C : ℝ := ∑ e : Gamma, dist x₀ (𝒢.S e x₀)
  refine cauchySeq_of_le_geometric (𝒢.maxRatio : ℝ) C (NNReal.coe_lt_coe.mpr 𝒢.maxRatio_lt_one)
    fun m ↦ ?_
  rw [InfiniteGDPath.prefix_succ, gdWordMap_append, Function.comp_apply, gdWordMap_singleton]
  have hlip := (𝒢.lipschitzWith_gdWordMap (σ.prefix m)).dist_le_mul x₀ (𝒢.S (σ.edge m) x₀)
  rw [InfiniteGDPath.length_prefix, NNReal.coe_pow, mul_comm] at hlip
  refine hlip.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Finset.single_le_sum (f := fun e : Gamma ↦ dist x₀ (𝒢.S e x₀))
    (fun e _ ↦ dist_nonneg) (Finset.mem_univ (σ.edge m))

/-- The symbolic coding limit $\lim_{m \to \infty} S_{e_0} \circ \cdots \circ S_{e_{m-1}}(0)$
associated with an infinite admissible path $\sigma \in E_i^*$. -/
noncomputable def codingLimit {i : V} (σ : InfiniteGDPath 𝒢.I 𝒢.T i) :
    EuclideanSpace ℝ (Fin d) :=
  limUnder atTop (fun m ↦ gdWordMap 𝒢.S (σ.prefix m) 0)

theorem tendsto_gdWordMap_prefix_zero {i : V} (σ : InfiniteGDPath 𝒢.I 𝒢.T i) :
    Tendsto (fun m ↦ gdWordMap 𝒢.S (σ.prefix m) 0) atTop (𝓝 (𝒢.codingLimit σ)) :=
  (𝒢.cauchySeq_gdWordMap_prefix σ 0).tendsto_limUnder

private theorem tendsto_maxRatio_pow_mul (R : ℝ) :
    Tendsto (fun m : ℕ ↦ ((𝒢.maxRatio : ℝ) ^ m) * R) atTop (𝓝 0) := by
  have hr_nonneg : (0 : ℝ) ≤ (𝒢.maxRatio : ℝ) := 𝒢.maxRatio.coe_nonneg
  have hr_lt : (𝒢.maxRatio : ℝ) < 1 := NNReal.coe_lt_coe.mpr 𝒢.maxRatio_lt_one
  have hpow : Tendsto (fun m : ℕ ↦ (𝒢.maxRatio : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  have hmul : Tendsto (fun m : ℕ ↦ ((𝒢.maxRatio : ℝ) ^ m) * R) atTop (𝓝 (0 * R)) :=
    hpow.mul_const R
  rwa [zero_mul] at hmul

/-- Convergence of $S_{\sigma|_m}(x_0)$ to `codingLimit 𝒢 σ` for every initial seed
$x_0 \in \mathbb{R}^d$. -/
theorem tendsto_gdWordMap_prefix {i : V} (σ : InfiniteGDPath 𝒢.I 𝒢.T i)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m ↦ gdWordMap 𝒢.S (σ.prefix m) x₀) atTop (𝓝 (𝒢.codingLimit σ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(𝒢.tendsto_maxRatio_pow_mul (dist x₀ 0)).eventually (gt_mem_nhds (half_pos hε)),
    (𝒢.tendsto_gdWordMap_prefix_zero σ).eventually (Metric.ball_mem_nhds _ (half_pos hε))]
    with m hm₁ hm₂
  have hlip := (𝒢.lipschitzWith_gdWordMap (σ.prefix m)).dist_le_mul x₀ 0
  rw [InfiniteGDPath.length_prefix, NNReal.coe_pow] at hlip
  calc dist (gdWordMap 𝒢.S (σ.prefix m) x₀) (𝒢.codingLimit σ)
      ≤ dist (gdWordMap 𝒢.S (σ.prefix m) x₀) (gdWordMap 𝒢.S (σ.prefix m) 0) +
          dist (gdWordMap 𝒢.S (σ.prefix m) 0) (𝒢.codingLimit σ) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hlip.trans_lt hm₁) hm₂
    _ = ε := add_halves ε

/-- Independence of the symbolic coding limit from the initial point $x_0 \in \mathbb{R}^d$. -/
theorem limUnder_gdWordMap_prefix_eq {i : V} (σ : InfiniteGDPath 𝒢.I 𝒢.T i)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    limUnder atTop (fun m ↦ gdWordMap 𝒢.S (σ.prefix m) x₀) = 𝒢.codingLimit σ :=
  (𝒢.tendsto_gdWordMap_prefix σ x₀).limUnder_eq

private theorem tendsto_gdWordMap_prefix_of_bounded {i : V} (σ : InfiniteGDPath 𝒢.I 𝒢.T i)
    {y : ℕ → EuclideanSpace ℝ (Fin d)} (hy : Bornology.IsBounded (Set.range y)) :
    Tendsto (fun m ↦ gdWordMap 𝒢.S (σ.prefix m) (y m)) atTop (𝓝 (𝒢.codingLimit σ)) := by
  obtain ⟨R, hR⟩ := hy.subset_closedBall 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(𝒢.tendsto_maxRatio_pow_mul R).eventually (gt_mem_nhds (half_pos hε)),
    (𝒢.tendsto_gdWordMap_prefix_zero σ).eventually (Metric.ball_mem_nhds _ (half_pos hε))]
    with m hm₁ hm₂
  have hlip := (𝒢.lipschitzWith_gdWordMap (σ.prefix m)).dist_le_mul (y m) 0
  rw [InfiniteGDPath.length_prefix, NNReal.coe_pow] at hlip
  have hyR : dist (y m) 0 ≤ R := mem_closedBall.mp (hR (mem_range_self m))
  calc dist (gdWordMap 𝒢.S (σ.prefix m) (y m)) (𝒢.codingLimit σ)
      ≤ dist (gdWordMap 𝒢.S (σ.prefix m) (y m)) (gdWordMap 𝒢.S (σ.prefix m) 0) +
          dist (gdWordMap 𝒢.S (σ.prefix m) 0) (𝒢.codingLimit σ) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
        add_lt_add ((hlip.trans (mul_le_mul_of_nonneg_left hyR (by positivity))).trans_lt hm₁) hm₂
    _ = ε := add_halves ε

/-- Every symbolic coding limit of an infinite path starting at $i$ lies in the attractor $A_i$. -/
theorem codingLimit_mem_attractor {i : V} (σ : InfiniteGDPath 𝒢.I 𝒢.T i) :
    𝒢.codingLimit σ ∈ 𝒢.attractor i := by
  choose y hy using fun m : ℕ ↦ 𝒢.attractor_nonempty (σ.vertex m)
  have hy_bdd : Bornology.IsBounded (Set.range y) :=
    𝒢.isCompact_gdSet.isBounded.subset (range_subset_iff.mpr fun m ↦
      𝒢.attractor_subset_gdSet (σ.vertex m) (hy m))
  have hmem : ∀ m : ℕ, gdWordMap 𝒢.S (σ.prefix m) (y m) ∈ 𝒢.attractor i := fun m ↦ by
    have hcell : gdWordMap 𝒢.S (σ.prefix m) (y m) ∈
        gdCell 𝒢.T 𝒢.S 𝒢.attractor i (σ.prefix m) :=
      ⟨y m, by simpa using hy m, rfl⟩
    exact 𝒢.gdCell_subset_attractor (σ.isAdmissibleGDFrom_prefix m) hcell
  exact (𝒢.isCompact_attractor i).isClosed.mem_of_tendsto
    (𝒢.tendsto_gdWordMap_prefix_of_bounded σ hy_bdd) (Eventually.of_forall hmem)

/-- Surjectivity of symbolic coding onto $A_i$: every point $x \in A_i$ is `codingLimit 𝒢 σ` for
some infinite admissible path $\sigma \in E_i^*$ (`main.tex` line 430). -/
theorem exists_infiniteGDPath_codingLimit_eq {i : V} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ 𝒢.attractor i) :
    ∃ σ : InfiniteGDPath 𝒢.I 𝒢.T i, 𝒢.codingLimit σ = x := by
  have hstep : ∀ (k : V) (y : EuclideanSpace ℝ (Fin d)), y ∈ 𝒢.attractor k →
      ∃ (e : Gamma) (y' : EuclideanSpace ℝ (Fin d)),
        𝒢.I e = k ∧ y' ∈ 𝒢.attractor (𝒢.T e) ∧ 𝒢.S e y' = y := by
    intro k y hy
    rw [𝒢.attractor_eq_biUnion_edgesFrom k, mem_iUnion₂] at hy
    obtain ⟨e, he, y', hy', rfl⟩ := hy
    exact ⟨e, y', he, hy', rfl⟩
  let State := Σ k : V, {y : EuclideanSpace ℝ (Fin d) // y ∈ 𝒢.attractor k}
  let next : State → Gamma × State := fun ⟨k, ⟨y, hy⟩⟩ ↦
    let h := hstep k y hy
    let e := Classical.choose h
    let y' := Classical.choose (Classical.choose_spec h)
    let hs := Classical.choose_spec (Classical.choose_spec h)
    ⟨e, ⟨𝒢.T e, ⟨y', hs.2.1⟩⟩⟩
  let state : ℕ → State := Nat.rec ⟨i, ⟨x, hx⟩⟩ (fun _ s ↦ (next s).2)
  let edgeSeq : ℕ → Gamma := fun m ↦ (next (state m)).1
  have hinit : ∀ m : ℕ, 𝒢.I (edgeSeq m) = (state m).1 := fun m ↦
    (Classical.choose_spec (Classical.choose_spec
      (hstep (state m).1 (state m).2.1 (state m).2.2))).1
  let σ : InfiniteGDPath 𝒢.I 𝒢.T i :=
    { edge := edgeSeq
      init_zero := hinit 0
      chain := fun m ↦ hinit (m + 1) }
  have hpt : ∀ m : ℕ, gdWordMap 𝒢.S (σ.prefix m) (state m).2.1 = x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        have hmap : 𝒢.S (edgeSeq m) (state (m + 1)).2.1 = (state m).2.1 :=
          (Classical.choose_spec (Classical.choose_spec
            (hstep (state m).1 (state m).2.1 (state m).2.2))).2.2
        rw [InfiniteGDPath.prefix_succ, gdWordMap_append, Function.comp_apply,
          gdWordMap_singleton]
        change gdWordMap 𝒢.S (σ.prefix m) (𝒢.S (edgeSeq m) (state (m + 1)).2.1) = x
        rw [hmap, ih]
  refine ⟨σ, ?_⟩
  have hy_bdd : Bornology.IsBounded (Set.range fun m : ℕ ↦ (state m).2.1) :=
    𝒢.isCompact_gdSet.isBounded.subset (range_subset_iff.mpr fun m ↦
      𝒢.attractor_subset_gdSet (state m).1 (state m).2.2)
  have hlim : Tendsto (fun m : ℕ ↦ gdWordMap 𝒢.S (σ.prefix m) (state m).2.1)
      atTop (𝓝 (𝒢.codingLimit σ)) :=
    𝒢.tendsto_gdWordMap_prefix_of_bounded σ hy_bdd
  simp_rw [hpt] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end CodingLimit

/-! ### Separation Conditions, Bi-Lipschitz Systems, and Bounded Distortion -/

section SeparationAndDistortion

variable {V Gamma : Type*} [Fintype V] [DecidableEq V] [Fintype Gamma] [DecidableEq Gamma]
  {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)

/-- The *strong separation condition* (SSC, `main.tex` lines 180–182): for every vertex $i \in V$
and distinct outgoing edges $e \ne e'$ from $i$, $S_e(A_{T(e)})$ and $S_{e'}(A_{T(e')})$ are
disjoint. -/
@[expose] def SatisfiesSSC : Prop :=
  ∀ (i : V) (e e' : Gamma), e ∈ gdEdgesFrom 𝒢.I i → e' ∈ gdEdgesFrom 𝒢.I i → e ≠ e' →
    Disjoint (𝒢.S e '' 𝒢.attractor (𝒢.T e)) (𝒢.S e' '' 𝒢.attractor (𝒢.T e'))

/-- The *open set condition* (OSC, `main.tex` lines 184–189): there exists a family
$(U_i)_{i \in V}$ of nonempty bounded open sets such that for every $i \in V$,
$S_e(U_{T(e)}) \subseteq U_i$ for all $e \in \Gamma(i)$, and
$S_e(U_{T(e)}) \cap S_{e'}(U_{T(e')}) = \emptyset$ for distinct $e, e' \in \Gamma(i)$. -/
@[expose] def SatisfiesOSC : Prop :=
  ∃ U : V → Set (EuclideanSpace ℝ (Fin d)),
    (∀ i : V, IsOpen (U i) ∧ Bornology.IsBounded (U i) ∧ (U i).Nonempty) ∧
    (∀ i : V, ∀ e ∈ gdEdgesFrom 𝒢.I i, 𝒢.S e '' U (𝒢.T e) ⊆ U i) ∧
    (∀ i : V, ∀ e ∈ gdEdgesFrom 𝒢.I i, ∀ e' ∈ gdEdgesFrom 𝒢.I i, e ≠ e' →
      Disjoint (𝒢.S e '' U (𝒢.T e)) (𝒢.S e' '' U (𝒢.T e')))

/-- For any family $(U_i)_{i \in V}$ of nonempty open sets satisfying the open set condition
inclusions, $A_i \subseteq \overline{U_i}$ for every $i \in V$ (`main.tex` line 331). -/
theorem attractor_subset_closure_openSet
    {U : V → Set (EuclideanSpace ℝ (Fin d))}
    (hU_ne : ∀ i : V, (U i).Nonempty)
    (hU_sub : ∀ i : V, ∀ e ∈ gdEdgesFrom 𝒢.I i, 𝒢.S e '' U (𝒢.T e) ⊆ U i) (i : V) :
    𝒢.attractor i ⊆ closure (U i) := by
  choose u₀ hu₀ using hU_ne
  have hu₀_bdd : Bornology.IsBounded (Set.range u₀) := (Set.finite_range u₀).isBounded
  intro x hx
  obtain ⟨σ, rfl⟩ := 𝒢.exists_infiniteGDPath_codingLimit_eq hx
  have hmem : ∀ m : ℕ, gdWordMap 𝒢.S (σ.prefix m) (u₀ (σ.vertex m)) ∈ U i := by
    have hgen : ∀ (k : V) (w : List Gamma), IsAdmissibleGDFrom 𝒢.I 𝒢.T k w →
        gdWordMap 𝒢.S w (u₀ (gdPathTerm 𝒢.T k w)) ∈ U k := by
      intro k w hw
      induction w generalizing k with
      | nil => exact hu₀ k
      | cons e u ih =>
          rcases hw with ⟨he, hu⟩
          rw [gdWordMap_cons, gdPathTerm_cons, Function.comp_apply]
          exact hU_sub k e he (mem_image_of_mem (𝒢.S e) (ih (𝒢.T e) hu))
    intro m
    simpa only [InfiniteGDPath.gdPathTerm_prefix] using
      hgen i (σ.prefix m) (σ.isAdmissibleGDFrom_prefix m)
  have htend := 𝒢.tendsto_gdWordMap_prefix_of_bounded σ
    (hu₀_bdd.subset fun _ ⟨m, hm⟩ ↦ ⟨σ.vertex m, hm⟩)
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- Every GDIFS satisfying the strong separation condition satisfies the open set condition
(`main.tex` line 191). -/
theorem SatisfiesSSC.satisfiesOSC (hssc : 𝒢.SatisfiesSSC) : 𝒢.SatisfiesOSC := by
  let K : Gamma → Set (EuclideanSpace ℝ (Fin d)) :=
    fun e ↦ 𝒢.S e '' 𝒢.attractor (𝒢.T e)
  have hK_comp : ∀ e : Gamma, IsCompact (K e) :=
    fun e ↦ (𝒢.isCompact_attractor (𝒢.T e)).image (𝒢.lipschitzWith e).continuous
  have hK_ne : ∀ e : Gamma, (K e).Nonempty :=
    fun e ↦ (𝒢.attractor_nonempty (𝒢.T e)).image (𝒢.S e)
  have hpair : ∀ (e₁ e₂ : Gamma), 𝒢.I e₁ = 𝒢.I e₂ → e₁ ≠ e₂ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K e₁, ∀ y ∈ K e₂, δ ≤ dist x y := by
    intro e₁ e₂ hsrc hne
    have hdisj : Disjoint (K e₁) (K e₂) := hssc (𝒢.I e₁) e₁ e₂ rfl hsrc.symm hne
    obtain ⟨x₀, hx₀, hmin⟩ :=
      (hK_comp e₁).exists_isMinOn (hK_ne e₁) (Metric.continuous_infDist_pt (K e₂)).continuousOn
    obtain ⟨y₀, hy₀, hmin₂⟩ :=
      (hK_comp e₂).exists_isMinOn (hK_ne e₂) (continuous_const.dist continuous_id).continuousOn
    have hy₀_eq : Metric.infDist x₀ (K e₂) = dist x₀ y₀ :=
      le_antisymm (Metric.infDist_le_dist_of_mem hy₀)
        ((Metric.le_infDist (hK_ne e₂)).mpr fun y hy ↦ hmin₂ hy)
    have hpos : 0 < dist x₀ y₀ := dist_pos.mpr fun h ↦ disjoint_left.mp hdisj hx₀ (h ▸ hy₀)
    refine ⟨dist x₀ y₀, hpos, fun x hx y hy ↦ ?_⟩
    rw [← hy₀_eq]
    exact (hmin hx).trans (Metric.infDist_le_dist_of_mem hy)
  let sep : Gamma → Gamma → ℝ := fun e₁ e₂ ↦
    @dite ℝ (𝒢.I e₁ = 𝒢.I e₂ ∧ e₁ ≠ e₂) (Classical.propDecidable _)
      (fun h ↦ Classical.choose (hpair e₁ e₂ h.1 h.2)) (fun _ ↦ 1)
  have hsep_pos : ∀ e₁ e₂ : Gamma, 0 < sep e₁ e₂ := by
    intro e₁ e₂
    dsimp only [sep]
    split
    · next h => exact (Classical.choose_spec (hpair e₁ e₂ h.1 h.2)).1
    · exact zero_lt_one
  have hfin₂ : ∀ (e₁ : Gamma) (S₂ : Finset Gamma), ∃ D : ℝ, 0 < D ∧ ∀ e₂ ∈ S₂, D ≤ sep e₁ e₂ := by
    intro e₁ S₂
    induction S₂ using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert e₂ S₂ _ ih =>
        obtain ⟨D, hD0, hD⟩ := ih
        refine ⟨min (sep e₁ e₂) D, lt_min (hsep_pos e₁ e₂) hD0, fun e hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with rfl | hmemS
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hD e hmemS)
  have hfin₁ : ∀ S₁ : Finset Gamma, ∃ D : ℝ, 0 < D ∧ ∀ e₁ ∈ S₁, ∀ e₂ : Gamma, D ≤ sep e₁ e₂ := by
    intro S₁
    induction S₁ using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert e₁ S₁ _ ih =>
        obtain ⟨D₁, hD₁0, hD₁⟩ := hfin₂ e₁ Finset.univ
        obtain ⟨D₂, hD₂0, hD₂⟩ := ih
        refine ⟨min D₁ D₂, lt_min hD₁0 hD₂0, fun e hmem e₂ ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with rfl | hmemS
        · exact (min_le_left _ _).trans (hD₁ e₂ (Finset.mem_univ e₂))
        · exact (min_le_right _ _).trans (hD₂ e hmemS e₂)
  obtain ⟨D, hD_pos, hD_le⟩ := hfin₁ Finset.univ
  let δ : ℝ := D / 2
  have hδ_pos : 0 < δ := half_pos hD_pos
  have hbdd : ∀ k : V, Bornology.IsBounded (Metric.thickening δ (𝒢.attractor k)) := fun k ↦ by
    obtain ⟨R, hR⟩ := (𝒢.isCompact_attractor k).isBounded.subset_closedBall 0
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨δ + R, fun z hz ↦ ?_⟩
    obtain ⟨a, ha, hza⟩ := Metric.mem_thickening_iff.mp hz
    exact Metric.mem_closedBall.mpr
      ((dist_triangle z a 0).trans (add_le_add hza.le (Metric.mem_closedBall.mp (hR ha))))
  refine ⟨fun k ↦ Metric.thickening δ (𝒢.attractor k),
    fun k ↦ ⟨Metric.isOpen_thickening, hbdd k,
      (𝒢.attractor_nonempty k).mono (Metric.self_subset_thickening hδ_pos _)⟩,
    fun i e he z ⟨x, hx, hxz⟩ ↦ ?_,
    fun i e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hx
    rw [Metric.mem_thickening_iff]
    refine ⟨𝒢.S e a, ?_, ?_⟩
    · rw [𝒢.attractor_eq_biUnion_edgesFrom i]
      exact mem_iUnion₂.mpr ⟨e, he, a, ha, rfl⟩
    · calc dist z (𝒢.S e a) = dist (𝒢.S e x) (𝒢.S e a) := by rw [← hxz]
        _ ≤ (Real.toNNReal (𝒢.r e) : ℝ) * dist x a := (𝒢.lipschitzWith e).dist_le_mul x a
        _ ≤ 1 * dist x a := mul_le_mul_of_nonneg_right
              (NNReal.coe_le_coe.mpr (Real.toNNReal_lt_one.mpr (𝒢.r_lt_one e)).le) dist_nonneg
        _ < δ := by simpa using hxa
  · rw [disjoint_left]
    rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hz₂⟩
    obtain ⟨b₁, hb₁, hxb₁⟩ := Metric.mem_thickening_iff.mp hx₁
    obtain ⟨b₂, hb₂, hxb₂⟩ := Metric.mem_thickening_iff.mp hx₂
    have hcond : 𝒢.I e₁ = 𝒢.I e₂ ∧ e₁ ≠ e₂ := ⟨he₁.trans he₂.symm, hne⟩
    have hsep_eq : sep e₁ e₂ = Classical.choose (hpair e₁ e₂ hcond.1 hcond.2) :=
      dite_eq_left hcond
    have hD_pt : D ≤ dist (𝒢.S e₁ b₁) (𝒢.S e₂ b₂) :=
      (hD_le e₁ (Finset.mem_univ e₁) e₂).trans
        (hsep_eq ▸ (Classical.choose_spec (hpair e₁ e₂ hcond.1 hcond.2)).2
          (𝒢.S e₁ b₁) ⟨b₁, hb₁, rfl⟩ (𝒢.S e₂ b₂) ⟨b₂, hb₂, rfl⟩)
    have h1 : dist (𝒢.S e₁ b₁) (𝒢.S e₁ x₁) < δ :=
      ((𝒢.lipschitzWith e₁).dist_le_mul b₁ x₁).trans_lt <|
        (mul_le_of_le_one_left dist_nonneg
          (NNReal.coe_le_coe.mpr (Real.toNNReal_lt_one.mpr (𝒢.r_lt_one e₁)).le)).trans_lt
          (by rwa [dist_comm])
    have h2 : dist (𝒢.S e₂ x₂) (𝒢.S e₂ b₂) < δ :=
      ((𝒢.lipschitzWith e₂).dist_le_mul x₂ b₂).trans_lt <|
        (mul_le_of_le_one_left dist_nonneg
          (NNReal.coe_le_coe.mpr (Real.toNNReal_lt_one.mpr (𝒢.r_lt_one e₂)).le)).trans_lt hxb₂
    have htri : dist (𝒢.S e₁ b₁) (𝒢.S e₂ b₂) < D := by
      calc dist (𝒢.S e₁ b₁) (𝒢.S e₂ b₂)
          ≤ dist (𝒢.S e₁ b₁) (𝒢.S e₁ x₁) + dist (𝒢.S e₁ x₁) (𝒢.S e₂ b₂) := dist_triangle _ _ _
        _ = dist (𝒢.S e₁ b₁) (𝒢.S e₁ x₁) + dist (𝒢.S e₂ x₂) (𝒢.S e₂ b₂) := by rw [hz₂]
        _ < δ + δ := add_lt_add h1 h2
        _ = D := add_halves D
    linarith

/-- A GDIFS is *bi-Lipschitz* if every edge contraction $S_e$ has a strictly positive lower
Lipschitz constant $\mathrm{Lip}^-(S_e) > 0$. -/
@[expose] def IsBiLipschitzGDIFS : Prop :=
  ∀ e : Gamma, 0 < Metric.lowerLipschitzConst (𝒢.S e)

theorem IsBiLipschitzGDIFS.biLipschitzWith (hbi : 𝒢.IsBiLipschitzGDIFS) (e : Gamma) :
    ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ BiLipschitzWith c₁ c₂ (𝒢.S e) := by
  have hα : 0 < Metric.lowerLipschitzConst (𝒢.S e) := hbi e
  refine ⟨Real.toNNReal (Metric.lowerLipschitzConst (𝒢.S e))⁻¹,
    Real.toNNReal (𝒢.r e), Real.toNNReal_pos.mpr (inv_pos.mpr hα), ?_, 𝒢.lipschitzWith e⟩
  rw [antilipschitzWith_iff_le_mul_dist]
  intro x y
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hα.le), inv_mul_eq_div, le_div_iff₀' hα]
  exact Metric.mul_dist_le_dist_of_lowerLipschitzConst (𝒢.S e) x y

/-- The *bounded distortion property* (BDP, `main.tex` lines 231–233): there exists $K > 0$ such
that $\mathrm{Lip}^+(S_w) \le K \mathrm{Lip}^-(S_w)$ for all $i, j \in V$ and all
finite admissible paths $w \in E_{i,j}$. -/
@[expose] def SatisfiesBDP : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (i j : V) (w : List Gamma), w ∈ gdWordsBetween 𝒢.I 𝒢.T i j →
    Metric.lipschitzSeminorm (gdWordMap 𝒢.S w) ≤
      K * Metric.lowerLipschitzConst (gdWordMap 𝒢.S w)

end SeparationAndDistortion

end GraphDirectedIFS

/-! ### Planar Equivalence and Holes in `ℝ²` -/

/-- Canonical linear isometry identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
@[expose] noncomputable def planarIsometry : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)).trans
      Complex.equivRealProdCLM.symm.toLinearEquiv
  norm_map' x := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, sq]

/-- Canonical homeomorphism identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
@[expose] noncomputable def planarEquiv : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
  planarIsometry.toHomeomorph

@[simp]
theorem planarEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarEquiv x = (x.ofLp 0 : ℂ) + (x.ofLp 1 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [planarEquiv, planarIsometry]

@[simp]
theorem planarEquiv_symm_apply (z : ℂ) (i : Fin 2) :
    planarEquiv.symm z i = ![z.re, z.im] i := by
  fin_cases i <;> rfl

/-- A planar subset $X \subseteq \mathbb{R}^2$ has a *hole* (`main.tex` line 292) if there exists a
Jordan curve $J \subseteq X$ whose bounded interior component $J^0$ is disjoint from $X$. -/
@[expose] def HasHole (X : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ J : Set (EuclideanSpace ℝ (Fin 2)),
    TauCeti.IsJordanCurve (planarEquiv '' J) ∧
    J ⊆ X ∧
    Disjoint (planarEquiv ⁻¹' TauCeti.jordanInside (planarEquiv '' J)) X

theorem hasHole_def (X : Set (EuclideanSpace ℝ (Fin 2))) :
    HasHole X = (∃ J : Set (EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsJordanCurve (planarEquiv '' J) ∧
      J ⊆ X ∧
      Disjoint (planarEquiv ⁻¹' TauCeti.jordanInside (planarEquiv '' J)) X) :=
  rfl

/-- A planar subset $X \subseteq \mathbb{R}^2$ has an *interior hole* if there exists a Jordan
curve $J \subseteq X^\circ$ whose bounded interior component is not contained in $X$. -/
@[expose] def HasInteriorHole (X : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ J : Set (EuclideanSpace ℝ (Fin 2)),
    TauCeti.IsJordanCurve (planarEquiv '' J) ∧
    J ⊆ interior X ∧
    ¬ (planarEquiv ⁻¹' TauCeti.jordanInside (planarEquiv '' J) ⊆ X)

theorem hasInteriorHole_def (X : Set (EuclideanSpace ℝ (Fin 2))) :
    HasInteriorHole X = (∃ J : Set (EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsJordanCurve (planarEquiv '' J) ∧
      J ⊆ interior X ∧
      ¬ (planarEquiv ⁻¹' TauCeti.jordanInside (planarEquiv '' J) ⊆ X)) :=
  rfl

/-- A subsingleton planar set has no hole. -/
theorem not_hasHole_of_subsingleton {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Subsingleton) :
    ¬ HasHole X := by
  rintro ⟨J, hJ, hJX, -⟩
  exact hJ.not_subsingleton ((hX.anti hJX).image _)

/-! ### Section 1 Remarks and Lemmas -/

section Section1

/-- If every contraction $S_e$ of a GDIFS in $\mathbb{R}^d$ is injective, then
$S_e(A_k^\circ) = (S_e(A_k))^\circ$ for all $e \in \Gamma$ and $k \in V$. -/
theorem remark_1_1 {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e)) (e : Gamma) (k : V) :
    𝒢.S e '' interior (𝒢.attractor k) = interior (𝒢.S e '' 𝒢.attractor k) := by
  have hcont : Continuous (𝒢.S e) := (𝒢.lipschitzWith e).continuous
  refine Subset.antisymm
    (interior_maximal (image_mono interior_subset)
      (isOpen_interior.image_of_continuousOn_of_injOn
        (E := EuclideanSpace ℝ (Fin d)) (F := EuclideanSpace ℝ (Fin d))
        hcont.continuousOn (hinj e).injOn rfl))
    ?_
  rintro _ hy
  obtain ⟨x, hxA, rfl⟩ := interior_subset hy
  refine mem_image_of_mem (𝒢.S e) ?_
  have hsub : 𝒢.S e ⁻¹' interior (𝒢.S e '' 𝒢.attractor k) ⊆ 𝒢.attractor k := by
    intro z hz
    obtain ⟨w, hwA, hwz⟩ := interior_subset hz
    exact hinj e hwz ▸ hwA
  exact interior_maximal hsub (isOpen_interior.preimage hcont) hy

/-- Target-vertex interior commutation $S_e(A_{T(e)}^\circ) = (S_e(A_{T(e)}))^\circ$ under
injective edge contractions. -/
theorem remark_1_1_target {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e)) (e : Gamma) :
    𝒢.S e '' interior (𝒢.attractor (𝒢.T e)) = interior (𝒢.S e '' 𝒢.attractor (𝒢.T e)) :=
  remark_1_1 𝒢 hinj e (𝒢.T e)

/-- Monotonicity of Hausdorff dimension for subsets of $\mathbb{R}^d$. -/
theorem lemma_1_1_a {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : A ⊆ B) :
    dimH A ≤ dimH B := dimH_mono hAB

/-- Bi-Lipschitz invariance of Hausdorff dimension for subsets of $\mathbb{R}^d$. -/
theorem lemma_1_1_b {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c₁ c₂ : ℝ≥0} (hf : BiLipschitzOnWith c₁ c₂ f A) : dimH (f '' A) = dimH A := by
  refine le_antisymm hf.2.dimH_image_le ?_
  let g : A → f '' A := MapsTo.restrict f A (f '' A) (mapsTo_image f A)
  have hg : AntilipschitzWith c₁ g := fun x y ↦ hf.1 x.2 y.2
  have hA : dimH (univ : Set A) = dimH A := by
    rw [← isometry_subtype_coe.dimH_image (univ : Set A), image_univ, Subtype.range_coe]
  have hB : dimH (g '' univ) = dimH (f '' A) := by
    rw [← isometry_subtype_coe.dimH_image (g '' univ)]
    congr 1; ext y
    exact ⟨by rintro ⟨_, ⟨⟨a, ha⟩, -, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩,
      by rintro ⟨a, ha, rfl⟩; exact ⟨g ⟨a, ha⟩, ⟨⟨a, ha⟩, mem_univ _, rfl⟩, rfl⟩⟩
  calc dimH A = dimH (univ : Set A) := hA.symm
    _ ≤ dimH (g '' univ) := hg.le_dimH_image univ
    _ = dimH (f '' A) := hB

private theorem biLipschitzWith_gdWordMap {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hbi : 𝒢.IsBiLipschitzGDIFS) (w : List Gamma) :
    ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ BiLipschitzWith c₁ c₂ (gdWordMap 𝒢.S w) := by
  induction w with
  | nil => exact ⟨1, 1, zero_lt_one, BiLipschitzWith.id⟩
  | cons e u ih =>
      obtain ⟨c₁, c₂, hc₁, hu⟩ := ih
      obtain ⟨a₁, a₂, ha₁, he⟩ := GraphDirectedIFS.IsBiLipschitzGDIFS.biLipschitzWith 𝒢 hbi e
      exact ⟨c₁ * a₁, a₂ * c₂, mul_pos hc₁ ha₁, he.comp hu⟩

/-- For a strongly connected bi-Lipschitz GDIFS in $\mathbb{R}^d$, all attractor components $A_i$
have equal Hausdorff dimension. -/
theorem lemma_1_2 {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hconn : IsStronglyConnected 𝒢.I 𝒢.T) (hbi : 𝒢.IsBiLipschitzGDIFS) (i j : V) :
    dimH (𝒢.attractor i) = dimH (𝒢.attractor j) := by
  obtain ⟨w, -, hadm, hterm⟩ := hconn i j
  obtain ⟨w', -, hadm', hterm'⟩ := hconn j i
  obtain ⟨c₁, c₂, _, hw⟩ := biLipschitzWith_gdWordMap 𝒢 hbi w
  obtain ⟨c₁', c₂', _, hw'⟩ := biLipschitzWith_gdWordMap 𝒢 hbi w'
  have hsub : gdWordMap 𝒢.S w '' 𝒢.attractor j ⊆ 𝒢.attractor i := by
    simpa only [gdCell_def, hterm] using 𝒢.gdCell_subset_attractor hadm
  have hsub' : gdWordMap 𝒢.S w' '' 𝒢.attractor i ⊆ 𝒢.attractor j := by
    simpa only [gdCell_def, hterm'] using 𝒢.gdCell_subset_attractor hadm'
  have h1 : dimH (𝒢.attractor j) ≤ dimH (𝒢.attractor i) :=
    (lemma_1_1_b hw.biLipschitzOnWith).symm.trans_le (lemma_1_1_a hsub)
  have h2 : dimH (𝒢.attractor i) ≤ dimH (𝒢.attractor j) :=
    (lemma_1_1_b hw'.biLipschitzOnWith).symm.trans_le (lemma_1_1_a hsub')
  exact le_antisymm h2 h1

end Section1

end Papers.arxiv_2605_19097
