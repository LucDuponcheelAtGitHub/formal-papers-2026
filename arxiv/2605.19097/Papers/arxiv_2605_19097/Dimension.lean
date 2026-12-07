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

public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Papers.arxiv_2605_19097.Basic

/-!
# Box-Counting and Local Hausdorff Dimensions of Graph-Directed Attractors

Formalization of the box-counting and Hausdorff dimension results in Section 2
(`main.tex` lines 422–451) of Subhash Chandra, *Some topological
properties and bi-Lipschitz equivalence of graph-directed attractors* (`arXiv:2605.19097v2`).

## Main declarations

- `trivialComponentUnion`, `nonTrivialComponentPoints`: the union $\Theta(X)$ of singleton
  connected components of $X \subseteq \mathbb{R}^d$ and its complement $X \setminus \Theta(X)$.
- `image_nonTrivialComponentPoints_subset`, `gdWordMap_nonTrivialComponentPoints_subset`:
  preservation of $A_j \setminus \Theta(A_j)$ under injective edge and admissible word contractions.
- `GraphDirectedIFS.diam_gdCell_le`, `GraphDirectedIFS.codingLimit_mem_gdCell_prefix`,
  `GraphDirectedIFS.iInter_gdCell_prefix_eq_singleton`,
  `GraphDirectedIFS.tendsto_gdWordMap_prefix_of_mem_attractor`: cylinder diameter contraction,
  Cantor intersection along infinite admissible paths, and cylinder point convergence.
- `dense_nonTrivialComponentPoints`, `theorem_2_2`, `theorem_2_2_alt`: density of
  $A_i \setminus \Theta(A_i)$ in $A_i$, box-counting dimension invariance, and the
  strong-connectivity dichotomy.
- `GraphDirectedIFS.IsOSCOpenSets`, `GraphDirectedIFS.IsBiLipschitzGDIFS.biLipschitzWith_gdWordMap`,
  `theorem_2_3`: open-set-condition families and equality
  $\dim_{\mathrm{H}}(A_i \cap U_i) = \dim_{\mathrm{H}}(A_i) \iff A_i \cap U_i \ne \emptyset$.
- `twoVertexIntervalGDIFS`, `twoVertexIntervalOpenSets`, `dimH_twoVertexIntervalGDIFS_inter`:
  concrete two-vertex interval GDIFS in $\mathbb{R}^1$ jointly inhabiting all theorem hypotheses.

## Source correspondence

- Theorem 2.2 (`main.tex` lines 422–435): `trivialComponentUnion`, `nonTrivialComponentPoints`,
  `image_nonTrivialComponentPoints_subset`, `gdWordMap_nonTrivialComponentPoints_subset`,
  `GraphDirectedIFS.iInter_gdCell_prefix_eq_singleton`,
  `GraphDirectedIFS.tendsto_gdWordMap_prefix_of_mem_attractor`,
  `dense_nonTrivialComponentPoints`, `theorem_2_2`, and `theorem_2_2_alt`.
- Theorem 2.3 (`main.tex` lines 439–451):
  `GraphDirectedIFS.IsOSCOpenSets`, `GraphDirectedIFS.diam_gdCell_le`, and `theorem_2_3`.

## Formalization Notes

- Both the global dichotomy in `theorem_2_2_alt` (`main.tex` line 427) and `theorem_2_3`
  (`main.tex` lines 439–451, invoking Lemma 1.3 on line 449) rely on the standing
  strong-connectivity convention stated on `main.tex` line 178, which is included explicitly via
  `IsStronglyConnected`. In `dense_nonTrivialComponentPoints` and `theorem_2_2`, where
  $A_i \setminus \Theta(A_i) \ne \emptyset$ is assumed for every $i \in V$, strong connectivity is
  not needed and is omitted.
-/

public section

namespace Papers.arxiv_2605_19097

open Dynamics Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Trivial and Non-Trivial Connected Components -/

section ConnectedComponents

variable {d : ℕ}

/-- The union $\Theta(X) = \{x \in X \mid \mathrm{connectedComponentIn}\; X\; x = \{x\}\}$ of all
singleton connected components of $X \subseteq \mathbb{R}^d$. -/
def trivialComponentUnion (X : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ X | connectedComponentIn X x = {x}}

theorem trivialComponentUnion_def (X : Set (EuclideanSpace ℝ (Fin d))) :
    trivialComponentUnion X = {x ∈ X | connectedComponentIn X x = {x}} := by rfl

@[simp, grind =]
theorem mem_trivialComponentUnion_iff {X : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ trivialComponentUnion X ↔ x ∈ X ∧ connectedComponentIn X x = {x} := by rfl

/-- Inclusion $\Theta(X) \subseteq X$ of the singleton-component union. -/
theorem trivialComponentUnion_subset (X : Set (EuclideanSpace ℝ (Fin d))) :
    trivialComponentUnion X ⊆ X := fun _ hx ↦ hx.1

/-- The complement $X \setminus \Theta(X)$ consisting of all points of $X \subseteq \mathbb{R}^d$
whose connected component in $X$ is not a singleton. -/
def nonTrivialComponentPoints (X : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  X \ trivialComponentUnion X

theorem nonTrivialComponentPoints_def (X : Set (EuclideanSpace ℝ (Fin d))) :
    nonTrivialComponentPoints X = X \ trivialComponentUnion X := by rfl

@[simp, grind =]
theorem mem_nonTrivialComponentPoints_iff {X : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ nonTrivialComponentPoints X ↔ x ∈ X ∧ connectedComponentIn X x ≠ {x} := by
  rw [nonTrivialComponentPoints_def, Set.mem_sdiff, mem_trivialComponentUnion_iff]; tauto

/-- Inclusion $X \setminus \Theta(X) \subseteq X$ of the non-trivial connected-component locus. -/
theorem nonTrivialComponentPoints_subset (X : Set (EuclideanSpace ℝ (Fin d))) :
    nonTrivialComponentPoints X ⊆ X := sdiff_subset

private theorem exists_ne_mem_connectedComponentIn {X : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ nonTrivialComponentPoints X) :
    ∃ y ∈ connectedComponentIn X x, y ≠ x := by
  rcases mem_nonTrivialComponentPoints_iff.mp hx with ⟨hxX, hne⟩
  by_contra! hall
  refine hne (Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hall y hy)) ?_)
  exact singleton_subset_iff.mpr (mem_connectedComponentIn hxX)

end ConnectedComponents

/-! ### Preservation of Non-Trivial Components and Cylinder Contraction -/

/-- Under injective edge contractions, each edge map $S_e$ maps non-trivial connected-component
points of $A_{T(e)}$ into non-trivial connected-component points of $A_{I(e)}$. -/
theorem image_nonTrivialComponentPoints_subset {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e)) (e : Gamma) :
    𝒢.S e '' nonTrivialComponentPoints (𝒢.attractor (𝒢.T e)) ⊆
      nonTrivialComponentPoints (𝒢.attractor (𝒢.I e)) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hyC, hyx⟩ := exists_ne_mem_connectedComponentIn hx
  have hxA : x ∈ 𝒢.attractor (𝒢.T e) := (mem_nonTrivialComponentPoints_iff.mp hx).1
  have hedge_sub : 𝒢.S e '' 𝒢.attractor (𝒢.T e) ⊆ 𝒢.attractor (𝒢.I e) := by
    rw [𝒢.attractor_eq_biUnion_edgesFrom (𝒢.I e)]
    exact subset_biUnion_of_mem (u := fun η ↦ 𝒢.S η '' 𝒢.attractor (𝒢.T η))
      (mem_gdEdgesFrom_iff.mpr rfl)
  have hx_img : 𝒢.S e x ∈ 𝒢.attractor (𝒢.I e) := hedge_sub (mem_image_of_mem (𝒢.S e) hxA)
  refine mem_nonTrivialComponentPoints_iff.mpr ⟨hx_img, fun hsing ↦ ?_⟩
  let C : Set (EuclideanSpace ℝ (Fin d)) := connectedComponentIn (𝒢.attractor (𝒢.T e)) x
  have hC_pre : IsPreconnected (𝒢.S e '' C) :=
    isPreconnected_connectedComponentIn.image (𝒢.S e) (𝒢.lipschitzWith e).continuous.continuousOn
  have hC_sub : 𝒢.S e '' C ⊆ 𝒢.attractor (𝒢.I e) :=
    (image_mono (connectedComponentIn_subset _ _)).trans hedge_sub
  have hxC_img : 𝒢.S e x ∈ 𝒢.S e '' C := mem_image_of_mem (𝒢.S e) (mem_connectedComponentIn hxA)
  have hy_mem : 𝒢.S e y ∈ connectedComponentIn (𝒢.attractor (𝒢.I e)) (𝒢.S e x) :=
    hC_pre.subset_connectedComponentIn hxC_img hC_sub (mem_image_of_mem (𝒢.S e) hyC)
  rw [hsing, mem_singleton_iff] at hy_mem
  exact hyx (hinj e hy_mem)

/-- Under injective edge contractions, every admissible composite contraction $S_w$ starting at
vertex $i$ maps non-trivial connected-component points of $A_{T_i(w)}$ into non-trivial
connected-component points of $A_i$. -/
theorem gdWordMap_nonTrivialComponentPoints_subset {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e)) {i : V} {w : List Gamma}
    (hw : IsAdmissibleGDFrom 𝒢.I 𝒢.T i w) :
    gdWordMap 𝒢.S w '' nonTrivialComponentPoints (𝒢.attractor (gdPathTerm 𝒢.T i w)) ⊆
      nonTrivialComponentPoints (𝒢.attractor i) := by
  induction w generalizing i with
  | nil => simp
  | cons e u ih =>
      rcases hw with ⟨he, hu⟩
      rw [gdWordMap_cons, gdPathTerm_cons, image_comp]
      exact (image_mono (ih hu)).trans
        (he ▸ image_nonTrivialComponentPoints_subset 𝒢 hinj e)

namespace GraphDirectedIFS

section CylinderAndCoding

private def shiftPath {V Gamma : Type*} {I T : Gamma → V} {i : V}
    (σ : InfiniteGDPath I T i) (m : ℕ) : InfiniteGDPath I T (σ.vertex m) where
  edge k := σ.edge (m + k)
  init_zero := by simpa only [Nat.add_zero] using σ.init_edge m
  chain k := by simpa only [Nat.add_assoc] using σ.chain (m + k)

private theorem prefix_add_eq {V Gamma : Type*} {I T : Gamma → V} {i : V}
    (σ : InfiniteGDPath I T i) (m k : ℕ) :
    σ.prefix (m + k) = σ.prefix m ++ (shiftPath σ m).prefix k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, InfiniteGDPath.prefix_succ, ih, InfiniteGDPath.prefix_succ,
        List.append_assoc]
      rfl

variable {V Gamma : Type*} [Fintype V] [DecidableEq V]
  [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)

/-- Every cylinder cell $S_w(A_{T_i(w)})$ is compact. -/
theorem isCompact_gdCell (i : V) (w : List Gamma) :
    IsCompact (gdCell 𝒢.T 𝒢.S 𝒢.attractor i w) := by
  rw [gdCell_def]
  exact (𝒢.isCompact_attractor _).image (𝒢.lipschitzWith_gdWordMap w).continuous

/-- For every vertex $i \in V$ and finite word $w \in \Gamma^*$, the diameter of the cylinder cell
$S_w(A_{T_i(w)})$ is bounded above by $r^{|w|} \mathrm{diam}(\mathbf{A})$, where $r$ is
`𝒢.maxRatio` and $\mathbf{A}$ is `𝒢.gdSet`. -/
theorem diam_gdCell_le (i : V) (w : List Gamma) :
    Metric.diam (gdCell 𝒢.T 𝒢.S 𝒢.attractor i w) ≤
      ((𝒢.maxRatio : ℝ) ^ w.length) * Metric.diam 𝒢.gdSet := by
  rw [gdCell_def]
  have h1 := (𝒢.lipschitzWith_gdWordMap w).diam_image_le (𝒢.attractor (gdPathTerm 𝒢.T i w))
    (𝒢.isCompact_attractor _).isBounded
  rw [NNReal.coe_pow] at h1
  have h2 : Metric.diam (𝒢.attractor (gdPathTerm 𝒢.T i w)) ≤ Metric.diam 𝒢.gdSet :=
    Metric.diam_mono (𝒢.attractor_subset_gdSet _) 𝒢.isCompact_gdSet.isBounded
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Every symbolic coding limit `𝒢.codingLimit σ` lies in the level-$m$ cylinder cell
$S_{\sigma|_m}(A_{\sigma(m)})$ for all $m \in \mathbb{N}$. -/
theorem codingLimit_mem_gdCell_prefix {i : V} (σ : InfiniteGDPath 𝒢.I 𝒢.T i) (m : ℕ) :
    𝒢.codingLimit σ ∈ gdCell 𝒢.T 𝒢.S 𝒢.attractor i (σ.prefix m) := by
  let τ : InfiniteGDPath 𝒢.I 𝒢.T (σ.vertex m) := shiftPath σ m
  have hsubseq : Tendsto (fun k : ℕ ↦ gdWordMap 𝒢.S (σ.prefix (m + k)) 0)
      atTop (𝓝 (𝒢.codingLimit σ)) := by
    have hcomp := (𝒢.tendsto_gdWordMap_prefix_zero σ).comp (tendsto_add_atTop_nat m)
    simpa only [Function.comp_def, Nat.add_comm] using hcomp
  have himg : Tendsto (fun k : ℕ ↦ gdWordMap 𝒢.S (σ.prefix m) (gdWordMap 𝒢.S (τ.prefix k) 0))
      atTop (𝓝 (gdWordMap 𝒢.S (σ.prefix m) (𝒢.codingLimit τ))) :=
    ((𝒢.lipschitzWith_gdWordMap (σ.prefix m)).continuous.tendsto _).comp
      (𝒢.tendsto_gdWordMap_prefix_zero τ)
  have hfun : (fun k : ℕ ↦ gdWordMap 𝒢.S (σ.prefix (m + k)) 0) =
      fun k : ℕ ↦ gdWordMap 𝒢.S (σ.prefix m) (gdWordMap 𝒢.S (τ.prefix k) 0) := by
    ext k
    rw [prefix_add_eq σ m k, gdWordMap_append, Function.comp_apply]
  rw [hfun] at hsubseq
  have heq : 𝒢.codingLimit σ = gdWordMap 𝒢.S (σ.prefix m) (𝒢.codingLimit τ) :=
    tendsto_nhds_unique hsubseq himg
  rw [gdCell_def, σ.gdPathTerm_prefix m, heq]
  exact mem_image_of_mem _ (𝒢.codingLimit_mem_attractor τ)

/-- Exponential decay $r^m \mathrm{diam}(\mathbf{A}) \to 0$ as $m \to \infty$. -/
theorem tendsto_maxRatio_pow_mul_diam_gdSet :
    Tendsto (fun m : ℕ ↦ ((𝒢.maxRatio : ℝ) ^ m) * Metric.diam 𝒢.gdSet) atTop (𝓝 0) := by
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _)
      (NNReal.coe_lt_coe.mpr 𝒢.maxRatio_lt_one)).mul_const (Metric.diam 𝒢.gdSet)

/-- Cantor intersection formula along an infinite admissible path: the nested compact cylinder
cells $S_{\sigma|_m}(A_{\sigma(m)})$ intersect in the singleton `{𝒢.codingLimit σ}`. -/
theorem iInter_gdCell_prefix_eq_singleton {i : V} (σ : InfiniteGDPath 𝒢.I 𝒢.T i) :
    (⋂ m : ℕ, gdCell 𝒢.T 𝒢.S 𝒢.attractor i (σ.prefix m)) = {𝒢.codingLimit σ} := by
  refine Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr ?_)
    (singleton_subset_iff.mpr (mem_iInter.mpr (𝒢.codingLimit_mem_gdCell_prefix σ)))
  have hbound : ∀ m : ℕ, dist y (𝒢.codingLimit σ) ≤
      ((𝒢.maxRatio : ℝ) ^ m) * Metric.diam 𝒢.gdSet := fun m ↦
    (Metric.dist_le_diam_of_mem (𝒢.isCompact_gdCell i (σ.prefix m)).isBounded
      (mem_iInter.mp hy m) (𝒢.codingLimit_mem_gdCell_prefix σ m)).trans
      (by simpa only [InfiniteGDPath.length_prefix] using 𝒢.diam_gdCell_le i (σ.prefix m))
  exact dist_le_zero.mp (ge_of_tendsto' 𝒢.tendsto_maxRatio_pow_mul_diam_gdSet hbound)

/-- For any sequence of points $a_m \in A_{\sigma(m)}$, the cylinder evaluations
$S_{\sigma|_m}(a_m)$ converge to `𝒢.codingLimit σ` as $m \to \infty$. -/
theorem tendsto_gdWordMap_prefix_of_mem_attractor {i : V} (σ : InfiniteGDPath 𝒢.I 𝒢.T i)
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha : ∀ m : ℕ, a m ∈ 𝒢.attractor (σ.vertex m)) :
    Tendsto (fun m ↦ gdWordMap 𝒢.S (σ.prefix m) (a m)) atTop (𝓝 (𝒢.codingLimit σ)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) 𝒢.tendsto_maxRatio_pow_mul_diam_gdSet)
  have ham_cell : gdWordMap 𝒢.S (σ.prefix m) (a m) ∈
      gdCell 𝒢.T 𝒢.S 𝒢.attractor i (σ.prefix m) := by
    rw [gdCell_def, σ.gdPathTerm_prefix m]; exact mem_image_of_mem _ (ha m)
  exact (Metric.dist_le_diam_of_mem (𝒢.isCompact_gdCell i (σ.prefix m)).isBounded ham_cell
    (𝒢.codingLimit_mem_gdCell_prefix σ m)).trans
    (by simpa only [InfiniteGDPath.length_prefix] using 𝒢.diam_gdCell_le i (σ.prefix m))

end CylinderAndCoding

end GraphDirectedIFS

/-! ### Density of Non-Trivial Components and Box-Counting Dimension -/

/-- If every edge contraction of a GDIFS in $\mathbb{R}^d$ is injective and
$A_i \setminus \Theta(A_i)$ is nonempty for every vertex $i \in V$, then
$\overline{A_i \setminus \Theta(A_i)} = A_i$ for every $i \in V$. -/
theorem dense_nonTrivialComponentPoints {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e))
    (hne : ∀ i : V, (nonTrivialComponentPoints (𝒢.attractor i)).Nonempty) (i : V) :
    closure (nonTrivialComponentPoints (𝒢.attractor i)) = 𝒢.attractor i := by
  refine Subset.antisymm
    (closure_minimal (nonTrivialComponentPoints_subset _) (𝒢.isCompact_attractor i).isClosed)
    fun x hx ↦ ?_
  obtain ⟨σ, rfl⟩ := 𝒢.exists_infiniteGDPath_codingLimit_eq hx
  choose y hy using hne
  have hmem : ∀ m : ℕ, gdWordMap 𝒢.S (σ.prefix m) (y (σ.vertex m)) ∈
      nonTrivialComponentPoints (𝒢.attractor i) := fun m ↦ by
    have hsub := gdWordMap_nonTrivialComponentPoints_subset 𝒢 hinj (σ.isAdmissibleGDFrom_prefix m)
    rw [σ.gdPathTerm_prefix m] at hsub
    exact hsub (mem_image_of_mem _ (hy (σ.vertex m)))
  have htend := 𝒢.tendsto_gdWordMap_prefix_of_mem_attractor σ fun m ↦
    nonTrivialComponentPoints_subset _ (hy (σ.vertex m))
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- If every edge contraction of a GDIFS in $\mathbb{R}^d$ is injective and
$A_i \setminus \Theta(A_i)$ is nonempty for every vertex $i \in V$, then for every $i \in V$,
$A_i \setminus \Theta(A_i)$ has closure $A_i$ and shares both the upper and lower box-counting
dimensions of $A_i$. -/
theorem theorem_2_2 {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e))
    (hne : ∀ i : V, (nonTrivialComponentPoints (𝒢.attractor i)).Nonempty) (i : V) :
    closure (nonTrivialComponentPoints (𝒢.attractor i)) = 𝒢.attractor i ∧
      Metric.upperBoxDim (nonTrivialComponentPoints (𝒢.attractor i)) =
        Metric.upperBoxDim (𝒢.attractor i) ∧
      Metric.lowerBoxDim (nonTrivialComponentPoints (𝒢.attractor i)) =
        Metric.lowerBoxDim (𝒢.attractor i) := by
  have hcl := dense_nonTrivialComponentPoints 𝒢 hinj hne i
  refine ⟨hcl, ?_, ?_⟩
  · rw [← Metric.upperBoxDim_closure, hcl]
  · rw [← Metric.lowerBoxDim_closure, hcl]

/-- Dichotomy for strongly connected GDIFSs in $\mathbb{R}^d$ with injective edge contractions:
either $A_i \setminus \Theta(A_i)$ is dense in $A_i$ and preserves both upper and lower
box-counting dimensions for every $i \in V$, or $A_i \setminus \Theta(A_i) = \emptyset$ for every
$i \in V$. -/
theorem theorem_2_2_alt {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hconn : IsStronglyConnected 𝒢.I 𝒢.T)
    (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e)) :
    (∀ i : V,
      closure (nonTrivialComponentPoints (𝒢.attractor i)) = 𝒢.attractor i ∧
        Metric.upperBoxDim (nonTrivialComponentPoints (𝒢.attractor i)) =
          Metric.upperBoxDim (𝒢.attractor i) ∧
        Metric.lowerBoxDim (nonTrivialComponentPoints (𝒢.attractor i)) =
          Metric.lowerBoxDim (𝒢.attractor i)) ∨
      ∀ i : V, nonTrivialComponentPoints (𝒢.attractor i) = ∅ := by
  by_cases hempty : ∀ i : V, nonTrivialComponentPoints (𝒢.attractor i) = ∅
  · exact Or.inr hempty
  · push Not at hempty
    rcases hempty with ⟨j, hj_ne⟩
    have hne : ∀ i : V, (nonTrivialComponentPoints (𝒢.attractor i)).Nonempty := fun i ↦ by
      obtain ⟨w, -, hadm, hterm⟩ := hconn i j
      have hsub := gdWordMap_nonTrivialComponentPoints_subset 𝒢 hinj hadm
      rw [hterm] at hsub
      exact (hj_ne.image (gdWordMap 𝒢.S w)).mono hsub
    exact Or.inl (theorem_2_2 𝒢 hinj hne)

/-! ### Open-Set-Condition Families and Local Hausdorff Dimension -/

namespace GraphDirectedIFS

section OSCAndBiLipschitz

variable {V Gamma : Type*} [Fintype V] [DecidableEq V] [Fintype Gamma] [DecidableEq Gamma]
  {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)

/-- A vertex-indexed family $U : V \to \mathcal{P}(\mathbb{R}^d)$ satisfies the open set condition
for `𝒢` if each $U_i$ is open, bounded, and nonempty, $S_e(U_{T(e)}) \subseteq U_i$ for every
outgoing edge $e \in \Gamma(i)$, and $S_e(U_{T(e)})$ is disjoint from $S_{e'}(U_{T(e')})$ for
distinct $e, e' \in \Gamma(i)$. -/
def IsOSCOpenSets (U : V → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i : V, IsOpen (U i) ∧ Bornology.IsBounded (U i) ∧ (U i).Nonempty) ∧
    (∀ i : V, ∀ e ∈ gdEdgesFrom 𝒢.I i, 𝒢.S e '' U (𝒢.T e) ⊆ U i) ∧
    (∀ i : V, ∀ e ∈ gdEdgesFrom 𝒢.I i, ∀ e' ∈ gdEdgesFrom 𝒢.I i, e ≠ e' →
      Disjoint (𝒢.S e '' U (𝒢.T e)) (𝒢.S e' '' U (𝒢.T e')))

theorem isOSCOpenSets_def (U : V → Set (EuclideanSpace ℝ (Fin d))) :
    𝒢.IsOSCOpenSets U =
      ((∀ i : V, IsOpen (U i) ∧ Bornology.IsBounded (U i) ∧ (U i).Nonempty) ∧
        (∀ i : V, ∀ e ∈ gdEdgesFrom 𝒢.I i, 𝒢.S e '' U (𝒢.T e) ⊆ U i) ∧
        (∀ i : V, ∀ e ∈ gdEdgesFrom 𝒢.I i, ∀ e' ∈ gdEdgesFrom 𝒢.I i, e ≠ e' →
          Disjoint (𝒢.S e '' U (𝒢.T e)) (𝒢.S e' '' U (𝒢.T e')))) := by rfl

@[grind =]
theorem isOSCOpenSets_iff {U : V → Set (EuclideanSpace ℝ (Fin d))} :
    𝒢.IsOSCOpenSets U ↔
      (∀ i : V, IsOpen (U i) ∧ Bornology.IsBounded (U i) ∧ (U i).Nonempty) ∧
        (∀ i : V, ∀ e ∈ gdEdgesFrom 𝒢.I i, 𝒢.S e '' U (𝒢.T e) ⊆ U i) ∧
        (∀ i : V, ∀ e ∈ gdEdgesFrom 𝒢.I i, ∀ e' ∈ gdEdgesFrom 𝒢.I i, e ≠ e' →
          Disjoint (𝒢.S e '' U (𝒢.T e)) (𝒢.S e' '' U (𝒢.T e'))) := by rfl

/-- Characterization of `GraphDirectedIFS.SatisfiesOSC` as existence of an `IsOSCOpenSets`
family. -/
theorem satisfiesOSC_iff_exists_isOSCOpenSets :
    𝒢.SatisfiesOSC ↔ ∃ U : V → Set (EuclideanSpace ℝ (Fin d)), 𝒢.IsOSCOpenSets U := by rfl

/-- Every composite contraction $S_w$ of a bi-Lipschitz GDIFS is globally bi-Lipschitz with
strictly positive antilipschitz constant. -/
theorem IsBiLipschitzGDIFS.biLipschitzWith_gdWordMap {𝒢 : GraphDirectedIFS V Gamma d}
    (hbi : 𝒢.IsBiLipschitzGDIFS) (w : List Gamma) :
    ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ BiLipschitzWith c₁ c₂ (gdWordMap 𝒢.S w) := by
  induction w with
  | nil => exact ⟨1, 1, zero_lt_one, BiLipschitzWith.id⟩
  | cons e u ih =>
      obtain ⟨c₁, c₂, hc₁, hu⟩ := ih
      obtain ⟨a₁, a₂, ha₁, he⟩ := IsBiLipschitzGDIFS.biLipschitzWith 𝒢 hbi e
      exact ⟨c₁ * a₁, a₂ * c₂, mul_pos hc₁ ha₁, he.comp hu⟩

end OSCAndBiLipschitz

end GraphDirectedIFS

/-- For a strongly connected bi-Lipschitz GDIFS in $\mathbb{R}^d$ with open-set-condition sets
$(U_i)_{i \in V}$ and $\dim_{\mathrm{H}}(A_i) > 0$ for every $i \in V$, each intersection
$A_i \cap U_i$ has Hausdorff dimension $\dim_{\mathrm{H}}(A_i)$ if and only if $A_i \cap U_i$ is
nonempty. -/
theorem theorem_2_3 {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hconn : IsStronglyConnected 𝒢.I 𝒢.T) (hbi : 𝒢.IsBiLipschitzGDIFS)
    {U : V → Set (EuclideanSpace ℝ (Fin d))} (hU : 𝒢.IsOSCOpenSets U)
    (hdim : ∀ i : V, 0 < dimH (𝒢.attractor i)) (i : V) :
    dimH (𝒢.attractor i ∩ U i) = dimH (𝒢.attractor i) ↔
      (𝒢.attractor i ∩ U i).Nonempty := by
  constructor
  · intro heq
    by_contra hne
    have hempty : 𝒢.attractor i ∩ U i = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hzero : dimH (𝒢.attractor i) = 0 := by rw [← heq, hempty, dimH_empty]
    exact (hdim i).ne' hzero
  · rintro ⟨x₀, hx₀A, hx₀U⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.1 i).1 x₀ hx₀U
    obtain ⟨N, hN⟩ :=
      (𝒢.tendsto_maxRatio_pow_mul_diam_gdSet.eventually (Iio_mem_nhds (half_pos hδ))).exists
    have hx₀_mem : x₀ ∈ ⋃ w ∈ gdWordsFrom 𝒢.I 𝒢.T i N, gdCell 𝒢.T 𝒢.S 𝒢.attractor i w := by
      rwa [← 𝒢.attractor_eq_iUnion_gdWordsFrom N i]
    rcases mem_iUnion₂.mp hx₀_mem with ⟨w, hw, hx₀_cell⟩
    rcases mem_gdWordsFrom_iff.mp hw with ⟨hlen, hadm⟩
    have hcell_sub_ball : gdCell 𝒢.T 𝒢.S 𝒢.attractor i w ⊆ Metric.ball x₀ δ := fun y hy ↦ by
      rw [Metric.mem_ball]
      calc dist y x₀
          ≤ Metric.diam (gdCell 𝒢.T 𝒢.S 𝒢.attractor i w) :=
            Metric.dist_le_diam_of_mem (𝒢.isCompact_gdCell i w).isBounded hy hx₀_cell
        _ ≤ ((𝒢.maxRatio : ℝ) ^ N) * Metric.diam 𝒢.gdSet := by
            simpa only [hlen] using 𝒢.diam_gdCell_le i w
        _ < δ / 2 := hN
        _ < δ := half_lt_self hδ
    have hcell_sub : gdCell 𝒢.T 𝒢.S 𝒢.attractor i w ⊆ 𝒢.attractor i ∩ U i :=
      subset_inter (𝒢.gdCell_subset_attractor hadm) (hcell_sub_ball.trans hball)
    let k₁ : V := gdPathTerm 𝒢.T i w
    obtain ⟨c₁, c₂, -, hw_bi⟩ := hbi.biLipschitzWith_gdWordMap w
    have hdim_cell : dimH (gdCell 𝒢.T 𝒢.S 𝒢.attractor i w) = dimH (𝒢.attractor k₁) := by
      rw [gdCell_def]; exact lemma_1_1_b hw_bi.biLipschitzOnWith
    refine le_antisymm (lemma_1_1_a inter_subset_left) ?_
    calc dimH (𝒢.attractor i)
        = dimH (𝒢.attractor k₁) := lemma_1_2 𝒢 hconn hbi i k₁
      _ = dimH (gdCell 𝒢.T 𝒢.S 𝒢.attractor i w) := hdim_cell.symm
      _ ≤ dimH (𝒢.attractor i ∩ U i) := lemma_1_1_a hcell_sub

/-! ### Concrete Two-Vertex Interval System Non-Vacuity Check -/

section ConcreteExample

private noncomputable def unitBasis1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private theorem unitBasis1_apply : unitBasis1 0 = 1 := by simp [unitBasis1]

private theorem ext_fin_one {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

private noncomputable def lineEmbed (t : ℝ) : EuclideanSpace ℝ (Fin 1) := t • unitBasis1

private theorem isometry_lineEmbed : Isometry lineEmbed :=
  Isometry.of_dist_eq fun s t ↦ by
    have hnorm : ‖unitBasis1‖ = 1 := by simp [unitBasis1]
    rw [lineEmbed, lineEmbed, dist_eq_norm, ← sub_smul, norm_smul, hnorm, mul_one,
      Real.dist_eq, Real.norm_eq_abs]

/-- Concrete two-vertex strongly connected GDIFS in $\mathbb{R}^1$ whose two outgoing edges at each
vertex contract onto the left and right halves of $[0, 1]$ while swapping vertices in `Fin 2`. -/
noncomputable def twoVertexIntervalGDIFS : GraphDirectedIFS (Fin 2) (Fin 2 × Bool) 1 where
  I e := e.1
  T e := 1 - e.1
  S e x := (1 / 2 : ℝ) • x + (if e.2 then (1 / 2 : ℝ) else 0) • unitBasis1
  r _ := 1 / 2
  edgesFrom_nonempty i := ⟨(i, false), rfl⟩
  r_pos _ := by norm_num
  r_lt_one _ := by norm_num
  lipschitzWith e := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 1 / 2), dist_eq_norm, dist_eq_norm,
      add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Open interval family $U_i = \{x \in \mathbb{R}^1 \mid x_0 \in (0, 1)\}$ satisfying the open set
condition for `twoVertexIntervalGDIFS`. -/
def twoVertexIntervalOpenSets : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
  fun _ ↦ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1}

private theorem attractor_twoVertexIntervalGDIFS :
    twoVertexIntervalGDIFS.attractor = fun _ : Fin 2 ↦ lineEmbed '' Icc (0 : ℝ) 1 := by
  have himg_iff : ∀ x : EuclideanSpace ℝ (Fin 1),
      x ∈ lineEmbed '' Icc (0 : ℝ) 1 ↔ x 0 ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨by rintro ⟨t, ht, rfl⟩; simpa [lineEmbed, unitBasis1_apply] using ht,
      fun hx ↦ ⟨x 0, hx, ext_fin_one (by simp [lineEmbed, unitBasis1_apply])⟩⟩
  have hgd : IsMetricGraphDirected twoVertexIntervalGDIFS.I twoVertexIntervalGDIFS.T
      twoVertexIntervalGDIFS.S twoVertexIntervalGDIFS.r
      (fun _ : Fin 2 ↦ lineEmbed '' Icc (0 : ℝ) 1) := by
    refine ⟨twoVertexIntervalGDIFS.edgesFrom_nonempty,
      fun e ↦ ⟨twoVertexIntervalGDIFS.r_pos e, twoVertexIntervalGDIFS.r_lt_one e⟩,
      twoVertexIntervalGDIFS.lipschitzWith, fun i ↦ ⟨⟨lineEmbed 0, mem_image_of_mem _
        ⟨le_rfl, zero_le_one⟩⟩, isCompact_Icc.image isometry_lineEmbed.continuous, ?_⟩⟩
    ext x; rw [himg_iff]; simp only [mem_iUnion, mem_gdEdgesFrom_iff, mem_image]
    constructor
    · rintro ⟨hx0, hx1⟩
      rcases le_total (x 0) (1 / 2) with hle | hge
      · refine ⟨(i, false), rfl, (2 : ℝ) • x, (himg_iff _).mpr ?_,
          ext_fin_one (by simp [twoVertexIntervalGDIFS])⟩
        simp only [mem_Icc, PiLp.smul_apply, smul_eq_mul]; constructor <;> linarith
      · refine ⟨(i, true), rfl, (2 : ℝ) • x - unitBasis1, (himg_iff _).mpr ?_, ext_fin_one ?_⟩
        · simp only [mem_Icc, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitBasis1_apply]
          constructor <;> linarith
        · simp only [twoVertexIntervalGDIFS, ↓reduceIte, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul, unitBasis1_apply]
          ring
    · rintro ⟨⟨j, b⟩, rfl, y, hy, rfl⟩
      rcases (himg_iff y).mp hy with ⟨hy0, hy1⟩
      cases b <;>
        · simp only [twoVertexIntervalGDIFS, Bool.false_eq_true, ↓reduceIte, zero_smul, add_zero,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitBasis1_apply, mul_one]
          constructor <;> linarith
  exact (twoVertexIntervalGDIFS.attractor_unique hgd).symm

/-- Joint intended-domain verification on `twoVertexIntervalGDIFS`: the system is strongly
connected and bi-Lipschitz, satisfies `IsOSCOpenSets` with `twoVertexIntervalOpenSets`, has
nonempty non-trivial connected components at every vertex, and satisfies
$\dim_{\mathrm{H}}(A_i \cap U_i) = 1$ and
$\overline{\dim}_{\mathrm{B}}(A_i \setminus \Theta(A_i)) = \overline{\dim}_{\mathrm{B}}(A_i)$. -/
theorem dimH_twoVertexIntervalGDIFS_inter (i : Fin 2) :
    IsStronglyConnected twoVertexIntervalGDIFS.I twoVertexIntervalGDIFS.T ∧
      twoVertexIntervalGDIFS.IsBiLipschitzGDIFS ∧
      twoVertexIntervalGDIFS.IsOSCOpenSets twoVertexIntervalOpenSets ∧
      (nonTrivialComponentPoints (twoVertexIntervalGDIFS.attractor i)).Nonempty ∧
      dimH (twoVertexIntervalGDIFS.attractor i ∩ twoVertexIntervalOpenSets i) = 1 ∧
      Metric.upperBoxDim (nonTrivialComponentPoints (twoVertexIntervalGDIFS.attractor i)) =
        Metric.upperBoxDim (twoVertexIntervalGDIFS.attractor i) := by
  have hconn : IsStronglyConnected twoVertexIntervalGDIFS.I twoVertexIntervalGDIFS.T := by
    intro a b; fin_cases a <;> fin_cases b
    · exact ⟨[(0, false), (1, false)], by simp, ⟨rfl, rfl, trivial⟩, rfl⟩
    · exact ⟨[(0, false)], by simp, ⟨rfl, trivial⟩, rfl⟩
    · exact ⟨[(1, false)], by simp, ⟨rfl, trivial⟩, rfl⟩
    · exact ⟨[(1, false), (0, false)], by simp, ⟨rfl, rfl, trivial⟩, rfl⟩
  have hbi : twoVertexIntervalGDIFS.IsBiLipschitzGDIFS := fun e ↦ by
    have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := ⟨⟨0, unitBasis1, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp [unitBasis1_apply] at this⟩⟩
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (Metric.le_lowerLipschitzConst_of_forall fun x y ↦ ?_)
    simp only [twoVertexIntervalGDIFS, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), le_refl]
  have hinj : ∀ e : Fin 2 × Bool, Function.Injective (twoVertexIntervalGDIFS.S e) := fun e ↦ by
    obtain ⟨_, _, -, he⟩ := hbi.biLipschitzWith_gdWordMap [e]
    simpa only [gdWordMap_singleton] using he.injective
  have hhalfU : ∀ k : Fin 2, lineEmbed (1 / 2) ∈ twoVertexIntervalOpenSets k := fun _ ↦ by
    simp only [twoVertexIntervalOpenSets, lineEmbed, Set.mem_ofPred_eq, PiLp.smul_apply,
      smul_eq_mul, unitBasis1_apply, mul_one]
    norm_num
  have hU_bdd : ∀ k : Fin 2, Bornology.IsBounded (twoVertexIntervalOpenSets k) := fun _ ↦
    (isCompact_Icc.image isometry_lineEmbed.continuous).isBounded.subset fun x hx ↦
      ⟨x 0, ⟨hx.1.le, hx.2.le⟩, ext_fin_one (by simp [lineEmbed, unitBasis1_apply])⟩
  have hosc : twoVertexIntervalGDIFS.IsOSCOpenSets twoVertexIntervalOpenSets := by
    refine ⟨fun k ↦ ⟨isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0), hU_bdd k, ⟨_, hhalfU k⟩⟩,
      fun j e _ ↦ ?_, fun j e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
      rcases e with ⟨_, b⟩; cases b <;>
        · simp only [twoVertexIntervalOpenSets, twoVertexIntervalGDIFS, Set.mem_ofPred_eq,
            Bool.false_eq_true, ↓reduceIte, zero_smul, add_zero, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, unitBasis1_apply, mul_one]
          constructor <;> linarith
    · rw [disjoint_left]; rintro _ ⟨x₁, ⟨hx₁0, hx₁1⟩, rfl⟩ ⟨x₂, ⟨hx₂0, hx₂1⟩, hz⟩
      have hb : e₁.2 ≠ e₂.2 := fun hb ↦ hne (Prod.ext (he₁.trans he₂.symm) hb)
      have hz0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hz
      rcases e₁ with ⟨_, b₁⟩; rcases e₂ with ⟨_, b₂⟩
      cases b₁ <;> cases b₂ <;> first
        | exact hb rfl
        | (simp only [twoVertexIntervalGDIFS, Bool.false_eq_true, ↓reduceIte, zero_smul, add_zero,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitBasis1_apply, mul_one] at hz0
           linarith)
  have hnt : ∀ k : Fin 2,
      (nonTrivialComponentPoints (twoVertexIntervalGDIFS.attractor k)).Nonempty := fun k ↦ by
    rw [attractor_twoVertexIntervalGDIFS]
    have h0 : lineEmbed 0 ∈ lineEmbed '' Icc (0 : ℝ) 1 := mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
    have h1 : lineEmbed 1 ∈ lineEmbed '' Icc (0 : ℝ) 1 := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
    refine ⟨lineEmbed 0, mem_nonTrivialComponentPoints_iff.mpr ⟨h0, fun hsing ↦ ?_⟩⟩
    rw [(isPreconnected_Icc.image _
      isometry_lineEmbed.continuous.continuousOn).connectedComponentIn h0] at hsing
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (mem_singleton_iff.mp (hsing ▸ h1))
    simp [lineEmbed, unitBasis1_apply] at heq
  have hdim_eq : ∀ k : Fin 2, dimH (twoVertexIntervalGDIFS.attractor k) = 1 := fun k ↦ by
    rw [attractor_twoVertexIntervalGDIFS, isometry_lineEmbed.dimH_image]
    refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    simp [Real.dimH_of_mem_nhds hnhds]
  have hdim_pos : ∀ k : Fin 2, 0 < dimH (twoVertexIntervalGDIFS.attractor k) := fun k ↦
    (hdim_eq k).symm ▸ zero_lt_one
  have hinter_ne : (twoVertexIntervalGDIFS.attractor i ∩ twoVertexIntervalOpenSets i).Nonempty := by
    refine ⟨lineEmbed (1 / 2), ⟨?_, hhalfU i⟩⟩
    rw [attractor_twoVertexIntervalGDIFS]
    exact mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
  exact ⟨hconn, hbi, hosc, hnt i,
    ((theorem_2_3 twoVertexIntervalGDIFS hconn hbi hosc hdim_pos i).mpr hinter_ne).trans
      (hdim_eq i),
    (theorem_2_2 twoVertexIntervalGDIFS hinj hnt i).2.1⟩

end ConcreteExample

end Papers.arxiv_2605_19097

end
