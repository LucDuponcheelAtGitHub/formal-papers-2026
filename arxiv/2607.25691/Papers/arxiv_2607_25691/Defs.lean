module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu,
"Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces",
arXiv:2607.25691 (v2), https://arxiv.org/abs/2607.25691v2. Original paper copyright (c) 2026
Yuerong Bian, Xu Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Geometry.DiscreteConformal.HyperbolicExtension
public import PaperLib.Geometry.DiscreteConformal.VertexScaling

/-!
# Infinitely Triangulated Hyperbolic Surfaces, Vertex Scaling, and Combinatorial Yamabe Flows

Core definitions, single-triangle bridges, exhaustion subcomplexes, curvature bounds, and flow
predicates for the hyperbolic combinatorial Yamabe flow and its continuous extension on locally
finite infinitely triangulated surfaces without boundary (`arXiv:2607.25691v2`).

## Main declarations

- **Infinitely triangulated surfaces and vertex degrees**:
  `DiscreteConformal.IsInfTriangulatedSurface`,
  `DiscreteConformal.finite_adj_of_isInfTriangulatedSurface`,
  `DiscreteConformal.exists_two_opp_vertices_of_adj`,
  `DiscreteConformal.vertexDegree`, `DiscreteConformal.three_le_vertexDegree`.
- **Combinatorial metric-ball exhaustion subcomplexes**:
  `DiscreteConformal.IsSubcomplexTriangle`, `DiscreteConformal.subcomplexVerts`,
  `DiscreteConformal.subcomplexInnerVerts`, `DiscreteConformal.subcomplexBoundaryVerts`,
  `DiscreteConformal.iUnion_pos_subcomplexVerts_eq_univ`,
  `DiscreteConformal.exists_subset_subcomplexInnerVerts_of_finite`.
- **Piecewise hyperbolic metrics, vertex scaling, angles, area, and curvature**:
  `DiscreteConformal.IsPHMetric`, `DiscreteConformal.hyperConformalScale`,
  `DiscreteConformal.IsHyperVertexScaling`, `DiscreteConformal.phTriEta`,
  `DiscreteConformal.phCosAngle`, `DiscreteConformal.phTriAngle`, `DiscreteConformal.phTriArea`,
  `DiscreteConformal.hyperCombCurvature`, `DiscreteConformal.abs_hyperCombCurvature_le`,
  `DiscreteConformal.abs_hyperCombCurvature_sub_lt`.
- **Hyperbolic combinatorial Yamabe flow, uniform nondegeneracy, and extended flow**:
  `DiscreteConformal.hyperCurvature`, `DiscreteConformal.IsHyperYamabeFlowSol`,
  `DiscreteConformal.isHyperYamabeFlowSol_sub_iff`,
  `DiscreteConformal.IsHyperUniformlyNondegenerate`,
  `DiscreteConformal.yamabeAngleDelta`, `DiscreteConformal.yamabeShortTime`,
  `DiscreteConformal.phTriAdmissibleSpace`, `DiscreteConformal.phTriAngleExt`,
  `DiscreteConformal.IsGeneralizedPHMetric`, `DiscreteConformal.extHyperCurvature`,
  `DiscreteConformal.IsExtHyperYamabeFlowGlobalSol`, `DiscreteConformal.IsExtHyperYamabeFlowSol`.

## Source correspondence

Corresponds to Yuerong Bian and Xu Xu, *Combinatorial Yamabe flow on infinitely triangulated
hyperbolic surfaces*, `arXiv:2607.25691v2`:
- Section 1.1: infinitely triangulated surfaces without boundary (`IsInfTriangulatedSurface`),
  vertex degree (`vertexDegree`), piecewise hyperbolic metrics (`IsPHMetric`), combinatorial
  curvature (`\label{Eq: K}`, `hyperCombCurvature`), Definition 1.1 (`\label{Def: HVS}`,
  `hyperConformalScale`, `IsHyperVertexScaling`), Definition 1.2 (`\label{Def: CYF}`,
  `hyperCurvature`, `IsHyperYamabeFlowSol`), Definition 1.3
  (`IsHyperUniformlyNondegenerate`, `isHyperUniformlyNondegenerate_iff_min`,
  `IsHyperUniformlyNondegenerate.mono`).
- Section 2.2: single-triangle admissible space (`\label{thm: admiss}`,
  `phTriAdmissibleSpace`, `phTriAdmissibleSpace_eq_hyperUAdm`), extended interior angles
  (`\label{lemma:EXT}`, `phTriAngleExt`), generalized PH metrics (`IsGeneralizedPHMetric`),
  extended combinatorial curvature (`extHyperCurvature`), and extended hyperbolic combinatorial
  Yamabe flow (`\label{Eq: ECYF}`, `IsExtHyperYamabeFlowGlobalSol`, `IsExtHyperYamabeFlowSol`).
- Section 3 and Appendix: initial-data zero normalization (`isHyperYamabeFlowSol_sub_iff`),
  metric-ball exhaustion subcomplexes $\mathcal{T}_n = (V_n, E_n, F_n)$ (`IsSubcomplexTriangle`,
  `subcomplexVerts`, `subcomplexInnerVerts`, `subcomplexBoundaryVerts`,
  `iUnion_pos_subcomplexVerts_eq_univ`, `exists_subset_subcomplexInnerVerts_of_finite`), curvature
  bounds (`\label{eq:UK}`, `abs_hyperCombCurvature_le`, `abs_hyperCombCurvature_sub_lt`), and
  explicit short-time constants (`yamabeAngleDelta`, `yamabeShortTime`).

## Formalization Notes

None.
-/

@[expose] public section

namespace DiscreteConformal

open PreAbstractSimplicialComplex AbstractSimplicialComplex

/-! ### 1. Infinitely Triangulated Surfaces Without Boundary and Vertex Degrees -/

section InfTriangulatedSurface

variable {V : Type*}

/-- An abstract simplicial complex `T` on `V` is a locally finite infinitely triangulated surface
without boundary if `V` is infinite, `T` is pure of dimension `2`, its $1$-skeleton is connected,
and every vertex link is a finite link cycle. -/
def IsInfTriangulatedSurface (T : AbstractSimplicialComplex V) : Prop :=
  Infinite V ∧ T.IsPure 2 ∧ T.oneSkeleton.Connected ∧ ∀ i : V, (T.vertexLink i).IsLinkCycle

lemma isInfTriangulatedSurface_def (T : AbstractSimplicialComplex V) :
    IsInfTriangulatedSurface T ↔
      Infinite V ∧ T.IsPure 2 ∧ T.oneSkeleton.Connected ∧ ∀ i : V, (T.vertexLink i).IsLinkCycle :=
  Iff.rfl

@[simp, grind =]
lemma isInfTriangulatedSurface_iff {T : AbstractSimplicialComplex V} :
    IsInfTriangulatedSurface T ↔
      Infinite V ∧ T.IsPure 2 ∧ T.oneSkeleton.Connected ∧ ∀ i : V, (T.vertexLink i).IsLinkCycle :=
  Iff.rfl

lemma IsInfTriangulatedSurface.infinite {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) : Infinite V := hT.1

lemma IsInfTriangulatedSurface.nonempty {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) : Nonempty V := hT.2.2.1.nonempty

lemma IsInfTriangulatedSurface.isPure_two {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) : T.IsPure 2 := hT.2.1

lemma IsInfTriangulatedSurface.connected {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) : T.oneSkeleton.Connected := hT.2.2.1

lemma IsInfTriangulatedSurface.isLinkCycle {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (i : V) : (T.vertexLink i).IsLinkCycle := hT.2.2.2 i

/-- Every infinitely triangulated surface without boundary is a locally finite triangulated
surface. -/
theorem IsInfTriangulatedSurface.isLocallyFiniteSurface {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) : IsLocallyFiniteSurface T :=
  isLocallyFiniteSurface_iff.mpr ⟨hT.isPure_two, fun i ↦ Or.inl (hT.isLinkCycle i)⟩

/-- Every vertex of an infinitely triangulated surface has finitely many $1$-skeleton neighbors. -/
theorem finite_adj_of_isInfTriangulatedSurface {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (i : V) : {j : V | T.oneSkeleton.Adj i j}.Finite :=
  ((isLinkCycle_iff.mp (hT.isLinkCycle i)).1).subset fun _ hj ↦
    T.mem_vertices_vertexLink_iff.mpr hj

/-- The vertex type of any infinitely triangulated surface is countable. -/
theorem IsInfTriangulatedSurface.countable {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) : Countable V := by
  classical
  have : T.oneSkeleton.LocallyFinite := fun i ↦
    (finite_adj_of_isInfTriangulatedSurface hT i).fintype
  exact hT.connected.countable_of_locallyFinite

/-- Every $1$-skeleton edge `{i, j}` of an infinitely triangulated surface without boundary is
shared by exactly two distinct opposite vertices `k₁ ≠ k₂` forming triangles `{i, j, k₁}` and
`{i, j, k₂}`. -/
theorem exists_two_opp_vertices_of_adj {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {i j : V} (hadj : T.oneSkeleton.Adj i j) :
    ∃ k₁ k₂ : V, k₁ ≠ k₂ ∧ IsTriangle T i j k₁ ∧ IsTriangle T i j k₂ ∧
      ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂ := by
  have henc := (hT.isLinkCycle i).encard_neighbors_eq_two (T.mem_vertices_vertexLink_iff.mpr hadj)
  have hset_eq : {k : V | (T.vertexLink i).oneSkeleton.Adj j k} = {k : V | IsTriangle T i j k} :=
    Set.ext fun _ ↦ vertexLink_oneSkeleton_adj_iff_isTriangle
  rw [hset_eq] at henc
  obtain ⟨k₁, k₂, hne, hpair⟩ := Set.encard_eq_two.mp henc
  have hiff : ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂ := fun k ↦ by
    have hm : k ∈ {x : V | IsTriangle T i j x} ↔ k ∈ ({k₁, k₂} : Set V) := by rw [hpair]
    simpa using hm
  exact ⟨k₁, k₂, hne, (hiff k₁).mpr (Or.inl rfl), (hiff k₂).mpr (Or.inr rfl), hiff⟩

/-- Combinatorial degree $\deg(i)$ of a vertex `i : V` in `T`, defined as the finite cardinality
`ncard` of its $1$-skeleton neighbor set. -/
noncomputable def vertexDegree (T : AbstractSimplicialComplex V) (i : V) : ℕ :=
  {j : V | T.oneSkeleton.Adj i j}.ncard

lemma vertexDegree_def (T : AbstractSimplicialComplex V) (i : V) :
    vertexDegree T i = {j : V | T.oneSkeleton.Adj i j}.ncard := rfl

/-- The vertex degree of `i` in `T` equals the number of vertices in `T.vertexLink i`. -/
theorem vertexDegree_eq_vertexLink_ncard (T : AbstractSimplicialComplex V) (i : V) :
    vertexDegree T i = (T.vertexLink i).vertices.ncard := by
  rw [vertexDegree_def, show {j : V | T.oneSkeleton.Adj i j} = (T.vertexLink i).vertices from
    Set.ext fun _ ↦ T.mem_vertices_vertexLink_iff.symm]

/-- Every vertex in an infinitely triangulated surface without boundary has degree at least `3`. -/
theorem three_le_vertexDegree {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (i : V) : 3 ≤ vertexDegree T i := by
  rw [vertexDegree_eq_vertexLink_ncard]
  exact (hT.isLinkCycle i).three_le_ncard_vertices

/-- Every vertex in an infinitely triangulated surface without boundary has degree at least `1`. -/
theorem one_le_vertexDegree {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (i : V) : 1 ≤ vertexDegree T i :=
  le_trans (by decide : 1 ≤ 3) (three_le_vertexDegree hT i)

end InfTriangulatedSurface

/-! ### 2. Metric Balls and Exhaustion Subcomplexes $\mathcal{T}_n = (V_n, E_n, F_n)$ -/

section ExhaustionSubcomplexes

variable {V : Type*}

/-- Three vertices `i, j, k : V` form a triangle of the radius-`n` exhaustion subcomplex centered
at `i₀` if `{i, j, k}` is a triangle of `T` and all three vertices lie in the closed combinatorial
ball `T.oneSkeleton.metricBall i₀ n`. -/
def IsSubcomplexTriangle (T : AbstractSimplicialComplex V) (i₀ : V) (n : ℕ) (i j k : V) : Prop :=
  IsTriangle T i j k ∧ i ∈ T.oneSkeleton.metricBall i₀ n ∧
    j ∈ T.oneSkeleton.metricBall i₀ n ∧ k ∈ T.oneSkeleton.metricBall i₀ n

lemma isSubcomplexTriangle_def (T : AbstractSimplicialComplex V) (i₀ : V) (n : ℕ) (i j k : V) :
    IsSubcomplexTriangle T i₀ n i j k ↔ IsTriangle T i j k ∧ i ∈ T.oneSkeleton.metricBall i₀ n ∧
      j ∈ T.oneSkeleton.metricBall i₀ n ∧ k ∈ T.oneSkeleton.metricBall i₀ n := Iff.rfl

@[simp, grind =]
lemma isSubcomplexTriangle_iff {T : AbstractSimplicialComplex V} {i₀ : V} {n : ℕ} {i j k : V} :
    IsSubcomplexTriangle T i₀ n i j k ↔ IsTriangle T i j k ∧ i ∈ T.oneSkeleton.metricBall i₀ n ∧
      j ∈ T.oneSkeleton.metricBall i₀ n ∧ k ∈ T.oneSkeleton.metricBall i₀ n := Iff.rfl

lemma IsSubcomplexTriangle.swap_23 {T : AbstractSimplicialComplex V} {i₀ : V} {n : ℕ} {i j k : V}
    (h : IsSubcomplexTriangle T i₀ n i j k) : IsSubcomplexTriangle T i₀ n i k j :=
  ⟨h.1.swap_23, h.2.1, h.2.2.2, h.2.2.1⟩

lemma IsSubcomplexTriangle.swap_12 {T : AbstractSimplicialComplex V} {i₀ : V} {n : ℕ} {i j k : V}
    (h : IsSubcomplexTriangle T i₀ n i j k) : IsSubcomplexTriangle T i₀ n j i k :=
  ⟨h.1.swap_12, h.2.2.1, h.2.1, h.2.2.2⟩

lemma IsSubcomplexTriangle.rot {T : AbstractSimplicialComplex V} {i₀ : V} {n : ℕ} {i j k : V}
    (h : IsSubcomplexTriangle T i₀ n i j k) : IsSubcomplexTriangle T i₀ n j k i :=
  h.swap_12.swap_23

lemma IsSubcomplexTriangle.rot' {T : AbstractSimplicialComplex V} {i₀ : V} {n : ℕ} {i j k : V}
    (h : IsSubcomplexTriangle T i₀ n i j k) : IsSubcomplexTriangle T i₀ n k i j :=
  h.swap_23.swap_12

lemma IsSubcomplexTriangle.mono {T : AbstractSimplicialComplex V} {i₀ : V} {m n : ℕ}
    (hmn : m ≤ n) {i j k : V} (h : IsSubcomplexTriangle T i₀ m i j k) :
    IsSubcomplexTriangle T i₀ n i j k :=
  ⟨h.1, T.oneSkeleton.metricBall_mono hmn h.2.1, T.oneSkeleton.metricBall_mono hmn h.2.2.1,
    T.oneSkeleton.metricBall_mono hmn h.2.2.2⟩

/-- Vertex set $V_n$ of the radius-`n` exhaustion subcomplex centered at `i₀`, consisting of all
vertices belonging to at least one triangle in `IsSubcomplexTriangle T i₀ n`. -/
def subcomplexVerts (T : AbstractSimplicialComplex V) (i₀ : V) (n : ℕ) : Set V :=
  {v : V | ∃ j k : V, IsSubcomplexTriangle T i₀ n v j k}

lemma subcomplexVerts_def (T : AbstractSimplicialComplex V) (i₀ : V) (n : ℕ) :
    subcomplexVerts T i₀ n = {v : V | ∃ j k : V, IsSubcomplexTriangle T i₀ n v j k} := rfl

@[simp, grind =]
lemma mem_subcomplexVerts_iff {T : AbstractSimplicialComplex V} {i₀ v : V} {n : ℕ} :
    v ∈ subcomplexVerts T i₀ n ↔ ∃ j k : V, IsSubcomplexTriangle T i₀ n v j k := Iff.rfl

/-- Interior vertex set $\mathrm{int}(V_n)$ of the radius-`n` exhaustion subcomplex centered at
`i₀`, consisting of vertices in `subcomplexVerts T i₀ n` whose incident triangles in `T` all belong
to `IsSubcomplexTriangle T i₀ n`. -/
def subcomplexInnerVerts (T : AbstractSimplicialComplex V) (i₀ : V) (n : ℕ) : Set V :=
  {v : V | v ∈ subcomplexVerts T i₀ n ∧
    ∀ j k : V, IsTriangle T v j k → IsSubcomplexTriangle T i₀ n v j k}

lemma subcomplexInnerVerts_def (T : AbstractSimplicialComplex V) (i₀ : V) (n : ℕ) :
    subcomplexInnerVerts T i₀ n = {v : V | v ∈ subcomplexVerts T i₀ n ∧
      ∀ j k : V, IsTriangle T v j k → IsSubcomplexTriangle T i₀ n v j k} := rfl

@[simp, grind =]
lemma mem_subcomplexInnerVerts_iff {T : AbstractSimplicialComplex V} {i₀ v : V} {n : ℕ} :
    v ∈ subcomplexInnerVerts T i₀ n ↔ v ∈ subcomplexVerts T i₀ n ∧
      ∀ j k : V, IsTriangle T v j k → IsSubcomplexTriangle T i₀ n v j k := Iff.rfl

lemma subcomplexInnerVerts_subset_subcomplexVerts (T : AbstractSimplicialComplex V) (i₀ : V)
    (n : ℕ) : subcomplexInnerVerts T i₀ n ⊆ subcomplexVerts T i₀ n :=
  fun _ hv ↦ hv.1

/-- Boundary vertex set $\partial V_n = V_n \setminus \mathrm{int}(V_n)$ of the radius-`n`
exhaustion subcomplex centered at `i₀`. -/
def subcomplexBoundaryVerts (T : AbstractSimplicialComplex V) (i₀ : V) (n : ℕ) : Set V :=
  subcomplexVerts T i₀ n \ subcomplexInnerVerts T i₀ n

lemma subcomplexBoundaryVerts_def (T : AbstractSimplicialComplex V) (i₀ : V) (n : ℕ) :
    subcomplexBoundaryVerts T i₀ n = subcomplexVerts T i₀ n \ subcomplexInnerVerts T i₀ n := rfl

@[simp, grind =]
lemma mem_subcomplexBoundaryVerts_iff {T : AbstractSimplicialComplex V} {i₀ v : V} {n : ℕ} :
    v ∈ subcomplexBoundaryVerts T i₀ n ↔
      v ∈ subcomplexVerts T i₀ n ∧ v ∉ subcomplexInnerVerts T i₀ n := Iff.rfl

lemma subcomplexBoundaryVerts_subset_subcomplexVerts (T : AbstractSimplicialComplex V) (i₀ : V)
    (n : ℕ) : subcomplexBoundaryVerts T i₀ n ⊆ subcomplexVerts T i₀ n :=
  Set.sdiff_subset

/-- Every vertex of `subcomplexVerts T i₀ n` lies in `T.oneSkeleton.metricBall i₀ n`. -/
theorem subcomplexVerts_subset_metricBall (T : AbstractSimplicialComplex V) (i₀ : V) (n : ℕ) :
    subcomplexVerts T i₀ n ⊆ T.oneSkeleton.metricBall i₀ n :=
  fun _ ⟨_, _, hv⟩ ↦ hv.2.1

/-- On an infinitely triangulated surface, `subcomplexVerts T i₀ n` is finite. -/
theorem finite_subcomplexVerts {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (i₀ : V) (n : ℕ) : (subcomplexVerts T i₀ n).Finite := by
  classical
  have : T.oneSkeleton.LocallyFinite := fun v ↦
    (finite_adj_of_isInfTriangulatedSurface hT v).fintype
  exact (T.oneSkeleton.finite_metricBall i₀ n).subset (subcomplexVerts_subset_metricBall T i₀ n)

/-- On an infinitely triangulated surface, `subcomplexInnerVerts T i₀ n` is finite. -/
theorem finite_subcomplexInnerVerts {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (i₀ : V) (n : ℕ) :
    (subcomplexInnerVerts T i₀ n).Finite :=
  (finite_subcomplexVerts hT i₀ n).subset (subcomplexInnerVerts_subset_subcomplexVerts T i₀ n)

/-- On an infinitely triangulated surface, `subcomplexBoundaryVerts T i₀ n` is finite. -/
theorem finite_subcomplexBoundaryVerts {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (i₀ : V) (n : ℕ) :
    (subcomplexBoundaryVerts T i₀ n).Finite :=
  (finite_subcomplexVerts hT i₀ n).subset (subcomplexBoundaryVerts_subset_subcomplexVerts T i₀ n)

/-- Monotonicity of `subcomplexVerts T i₀ n` in the radius `n`. -/
theorem subcomplexVerts_mono {T : AbstractSimplicialComplex V} {i₀ : V} {m n : ℕ} (hmn : m ≤ n) :
    subcomplexVerts T i₀ m ⊆ subcomplexVerts T i₀ n :=
  fun _ ⟨j, k, h⟩ ↦ ⟨j, k, h.mono hmn⟩

/-- Monotonicity of `subcomplexInnerVerts T i₀ n` in the radius `n`. -/
theorem subcomplexInnerVerts_mono {T : AbstractSimplicialComplex V} {i₀ : V} {m n : ℕ}
    (hmn : m ≤ n) : subcomplexInnerVerts T i₀ m ⊆ subcomplexInnerVerts T i₀ n :=
  fun _ hv ↦ ⟨subcomplexVerts_mono hmn hv.1, fun j k htri ↦ (hv.2 j k htri).mono hmn⟩

/-- Interior and boundary vertex sets of the exhaustion subcomplex are disjoint. -/
theorem disjoint_subcomplexInnerVerts_boundaryVerts (T : AbstractSimplicialComplex V) (i₀ : V)
    (n : ℕ) : Disjoint (subcomplexInnerVerts T i₀ n) (subcomplexBoundaryVerts T i₀ n) :=
  disjoint_sdiff_self_right

/-- Interior and boundary vertex sets partition `subcomplexVerts T i₀ n`. -/
@[simp]
theorem subcomplexInnerVerts_union_boundaryVerts (T : AbstractSimplicialComplex V) (i₀ : V)
    (n : ℕ) :
    subcomplexInnerVerts T i₀ n ∪ subcomplexBoundaryVerts T i₀ n = subcomplexVerts T i₀ n :=
  Set.union_sdiff_cancel' (fun _ ↦ id) fun _ h ↦ h.1

/-- Every $1$-skeleton neighbor of an interior vertex in `subcomplexInnerVerts T i₀ n` belongs to
`subcomplexVerts T i₀ n`. -/
theorem adj_mem_subcomplexVerts_of_mem_subcomplexInnerVerts {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {i₀ v w : V} {n : ℕ}
    (hv : v ∈ subcomplexInnerVerts T i₀ n) (hadj : T.oneSkeleton.Adj v w) :
    w ∈ subcomplexVerts T i₀ n := by
  obtain ⟨k₁, _, _, htri₁, _, _⟩ := exists_two_opp_vertices_of_adj hT hadj
  exact ⟨v, k₁, (hv.2 w k₁ htri₁).swap_12⟩

/-- Every vertex in `T.oneSkeleton.metricBall i₀ n` belongs to
`subcomplexInnerVerts T i₀ (n + 1)`. -/
theorem mem_subcomplexInnerVerts_succ_of_mem_metricBall {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {i₀ v : V} {n : ℕ}
    (hv : v ∈ T.oneSkeleton.metricBall i₀ n) : v ∈ subcomplexInnerVerts T i₀ (n + 1) := by
  have hall : ∀ j k : V, IsTriangle T v j k → IsSubcomplexTriangle T i₀ (n + 1) v j k :=
    fun j k htri ↦ ⟨htri, T.oneSkeleton.metricBall_mono (Nat.le_succ n) hv,
      T.oneSkeleton.adj_mem_metricBall_succ hv htri.adj_12,
      T.oneSkeleton.adj_mem_metricBall_succ hv htri.adj_13⟩
  obtain ⟨m, hm, c, _, _, _, _, htri_c⟩ := exists_cyclic_enum_triangles (hT.isLinkCycle v)
  exact ⟨⟨_, _, hall _ _ (htri_c ⟨0, by omega⟩)⟩, hall⟩

/-- The positive-radius exhaustion vertex sets $V_n$ ($n \ge 1$) cover the entire vertex set `V`. -/
theorem iUnion_pos_subcomplexVerts_eq_univ {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (i₀ : V) :
    (⋃ n : {n : ℕ // 1 ≤ n}, subcomplexVerts T i₀ n.1) = Set.univ := by
  ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨p⟩ := hT.connected i₀ v
  have hv : v ∈ T.oneSkeleton.metricBall i₀ p.length :=
    T.oneSkeleton.mem_metricBall_iff_exists_walk.mpr ⟨p, le_rfl⟩
  exact ⟨⟨p.length + 1, by omega⟩, (mem_subcomplexInnerVerts_succ_of_mem_metricBall hT hv).1⟩

/-- Every finite subset `P ⊆ V` is contained in `subcomplexInnerVerts T i₀ n` for all sufficiently
large radii `n`. -/
theorem exists_subset_subcomplexInnerVerts_of_finite {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (i₀ : V) {P : Set V} (hP : P.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, P ⊆ subcomplexInnerVerts T i₀ n := by
  classical
  let rad : V → ℕ := fun v ↦ (hT.connected i₀ v).some.length + 1
  refine ⟨hP.toFinset.sup rad, fun n hn v hv ↦ ?_⟩
  have hmem : v ∈ subcomplexInnerVerts T i₀ (rad v) :=
    mem_subcomplexInnerVerts_succ_of_mem_metricBall hT
      (T.oneSkeleton.mem_metricBall_iff_exists_walk.mpr ⟨(hT.connected i₀ v).some, le_rfl⟩)
  exact subcomplexInnerVerts_mono (le_trans (Finset.le_sup (hP.mem_toFinset.mpr hv)) hn) hmem

end ExhaustionSubcomplexes

/-! ### 3. PH Metrics, Hyperbolic Vertex Scaling, Angles, Area, and Combinatorial Curvature -/

section PHMetricsAndCurvature

variable {V : Type*}

/-- A piecewise hyperbolic (PH) metric `d : V → V → ℝ` on `T` is symmetric, strictly positive on
$1$-skeleton edges, and satisfies strict triangle inequalities on all triangles of `T`. -/
def IsPHMetric (T : AbstractSimplicialComplex V) (d : V → V → ℝ) : Prop :=
  (∀ i j : V, d i j = d j i) ∧ (∀ i j : V, T.oneSkeleton.Adj i j → 0 < d i j) ∧
    (∀ i j k : V, IsTriangle T i j k → d j k < d i j + d i k)

lemma isPHMetric_def (T : AbstractSimplicialComplex V) (d : V → V → ℝ) :
    IsPHMetric T d ↔ (∀ i j : V, d i j = d j i) ∧
      (∀ i j : V, T.oneSkeleton.Adj i j → 0 < d i j) ∧
      (∀ i j k : V, IsTriangle T i j k → d j k < d i j + d i k) := Iff.rfl

@[simp, grind =]
lemma isPHMetric_iff {T : AbstractSimplicialComplex V} {d : V → V → ℝ} :
    IsPHMetric T d ↔ (∀ i j : V, d i j = d j i) ∧
      (∀ i j : V, T.oneSkeleton.Adj i j → 0 < d i j) ∧
      (∀ i j k : V, IsTriangle T i j k → d j k < d i j + d i k) := Iff.rfl

lemma IsPHMetric.symm {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) (i j : V) : d i j = d j i := hd.1 i j

lemma IsPHMetric.pos_of_adj {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j : V} (h : T.oneSkeleton.Adj i j) : 0 < d i j := hd.2.1 i j h

lemma IsPHMetric.triangle_ineq {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (h : IsTriangle T i j k) : d j k < d i j + d i k :=
  hd.2.2 i j k h

lemma IsPHMetric.pos_12 {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (h : IsTriangle T i j k) : 0 < d i j :=
  hd.pos_of_adj h.adj_12

lemma IsPHMetric.pos_13 {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (h : IsTriangle T i j k) : 0 < d i k :=
  hd.pos_of_adj h.adj_13

lemma IsPHMetric.pos_23 {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (h : IsTriangle T i j k) : 0 < d j k :=
  hd.pos_of_adj h.adj_23

private lemma cosh_two_mul_eq_one_add_two_sinh_sq (x : ℝ) :
    Real.cosh (2 * x) = 1 + 2 * Real.sinh x ^ 2 := by
  rw [two_mul, Real.cosh_add]
  linear_combination Real.cosh_sq_sub_sinh_sq x

private lemma exp_half_sq (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
  rw [sq, ← Real.exp_add, add_halves]

/-- Bobenko–Pinkall–Springborn hyperbolic vertex-scaling deformation `(u * d)(i, j)` satisfying
$\sinh(\tilde{d}_{ij} / 2) = e^{(u_i + u_j)/2} \sinh(d_{ij} / 2)$. -/
noncomputable def hyperConformalScale (u : V → ℝ) (d : V → V → ℝ) (i j : V) : ℝ :=
  2 * Real.arsinh (Real.exp ((u i + u j) / 2) * Real.sinh (d i j / 2))

lemma hyperConformalScale_def (u : V → ℝ) (d : V → V → ℝ) (i j : V) :
    hyperConformalScale u d i j =
      2 * Real.arsinh (Real.exp ((u i + u j) / 2) * Real.sinh (d i j / 2)) := rfl

@[simp, grind =]
lemma sinh_half_hyperConformalScale (u : V → ℝ) (d : V → V → ℝ) (i j : V) :
    Real.sinh (hyperConformalScale u d i j / 2) =
      Real.exp ((u i + u j) / 2) * Real.sinh (d i j / 2) := by
  rw [hyperConformalScale_def, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

/-- Half-length hyperbolic cosine under `hyperConformalScale`:
$\cosh(\tilde{d}_{ij} / 2) = \sqrt{1 + e^{u_i + u_j} \sinh^2(d_{ij} / 2)}$. -/
theorem cosh_half_hyperConformalScale (u : V → ℝ) (d : V → V → ℝ) (i j : V) :
    Real.cosh (hyperConformalScale u d i j / 2) =
      Real.sqrt (1 + Real.exp (u i + u j) * Real.sinh (d i j / 2) ^ 2) := by
  rw [hyperConformalScale_def, mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_arsinh, mul_pow,
    exp_half_sq]

/-- Edge-length hyperbolic cosine under `hyperConformalScale`:
$\cosh \tilde{d}_{ij} = 1 + 2 e^{u_i + u_j} \sinh^2(d_{ij} / 2)$. -/
theorem cosh_hyperConformalScale (u : V → ℝ) (d : V → V → ℝ) (i j : V) :
    Real.cosh (hyperConformalScale u d i j) =
      1 + 2 * Real.exp (u i + u j) * Real.sinh (d i j / 2) ^ 2 := by
  rw [show hyperConformalScale u d i j = 2 * (hyperConformalScale u d i j / 2) by ring,
    cosh_two_mul_eq_one_add_two_sinh_sq, sinh_half_hyperConformalScale, mul_pow, exp_half_sq]
  ring

@[simp, grind =]
lemma hyperConformalScale_zero (d : V → V → ℝ) : hyperConformalScale 0 d = d := by
  ext i j
  simp only [hyperConformalScale_def, Pi.zero_apply, add_zero, zero_div, Real.exp_zero, one_mul,
    Real.arsinh_sinh]
  ring

@[simp, grind =]
lemma hyperConformalScale_hyperConformalScale (u v : V → ℝ) (d : V → V → ℝ) :
    hyperConformalScale u (hyperConformalScale v d) = hyperConformalScale (u + v) d := by
  ext i j
  have hexp : (u i + u j) / 2 + (v i + v j) / 2 = ((u + v) i + (u + v) j) / 2 := by
    simp only [Pi.add_apply]; ring
  rw [hyperConformalScale_def, sinh_half_hyperConformalScale, hyperConformalScale_def,
    ← mul_assoc, ← Real.exp_add, hexp]

lemma hyperConformalScale_symm {d : V → V → ℝ} (hd : ∀ i j : V, d i j = d j i) (u : V → ℝ)
    (i j : V) : hyperConformalScale u d i j = hyperConformalScale u d j i := by
  rw [hyperConformalScale_def, hyperConformalScale_def, add_comm (u i), hd i j]

private lemma arsinh_pos_iff {x : ℝ} : 0 < Real.arsinh x ↔ 0 < x := by
  rw [← Real.sinh_pos_iff, Real.sinh_arsinh]

private lemma arsinh_nonneg_iff {x : ℝ} : 0 ≤ Real.arsinh x ↔ 0 ≤ x := by
  rw [← Real.sinh_nonneg_iff, Real.sinh_arsinh]

/-- Positivity of `hyperConformalScale u d i j` whenever `0 < d i j`. -/
lemma hyperConformalScale_pos (u : V → ℝ) {d : V → V → ℝ} {i j : V} (hd : 0 < d i j) :
    0 < hyperConformalScale u d i j := by
  rw [hyperConformalScale_def]
  have hs : 0 < Real.sinh (d i j / 2) := Real.sinh_pos_iff.mpr (half_pos hd)
  exact mul_pos zero_lt_two (arsinh_pos_iff.mpr (mul_pos (Real.exp_pos _) hs))

lemma hyperConformalScale_nonneg (u : V → ℝ) {d : V → V → ℝ} {i j : V} (hd : 0 ≤ d i j) :
    0 ≤ hyperConformalScale u d i j := by
  rcases eq_or_lt_of_le hd with heq | hlt
  · simp [hyperConformalScale_def, ← heq]
  · exact (hyperConformalScale_pos u hlt).le

/-- Two PH metrics `d` and `d'` on `T` are related by a hyperbolic vertex scaling if there exists
`u : V → ℝ` such that $\sinh(d'_{ij} / 2) = e^{(u_i + u_j)/2} \sinh(d_{ij} / 2)$ on every
$1$-skeleton edge `{i, j}`. -/
def IsHyperVertexScaling (T : AbstractSimplicialComplex V) (d d' : V → V → ℝ) : Prop :=
  IsPHMetric T d ∧ IsPHMetric T d' ∧ ∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j →
    Real.sinh (d' i j / 2) = Real.exp ((u i + u j) / 2) * Real.sinh (d i j / 2)

lemma isHyperVertexScaling_def (T : AbstractSimplicialComplex V) (d d' : V → V → ℝ) :
    IsHyperVertexScaling T d d' ↔ IsPHMetric T d ∧ IsPHMetric T d' ∧
      ∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j →
        Real.sinh (d' i j / 2) = Real.exp ((u i + u j) / 2) * Real.sinh (d i j / 2) := Iff.rfl

/-- Characterization of `IsHyperVertexScaling` via `hyperConformalScale` on $1$-skeleton edges. -/
theorem isHyperVertexScaling_iff {T : AbstractSimplicialComplex V} {d d' : V → V → ℝ} :
    IsHyperVertexScaling T d d' ↔ IsPHMetric T d ∧ IsPHMetric T d' ∧
      ∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j → d' i j = hyperConformalScale u d i j := by
  rw [isHyperVertexScaling_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun u ↦
    forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hyperConformalScale_def, ← h, Real.arsinh_sinh]; ring
  · rw [h, sinh_half_hyperConformalScale]

/-! #### Exact Single-Triangle Bridge to `HyperbolicTriangle` and `HyperbolicExtension` -/

/-- Single-triangle hyperbolic edge-weight vector
`![2 * sinh(d j k / 2) ^ 2, 2 * sinh(d i k / 2) ^ 2, 2 * sinh(d i j / 2) ^ 2]` for vertex scaling
($\varepsilon \equiv 0$) on `(i, j, k)`. -/
noncomputable def phTriEta (d : V → V → ℝ) (i j k : V) : Fin 3 → ℝ :=
  ![2 * Real.sinh (d j k / 2) ^ 2, 2 * Real.sinh (d i k / 2) ^ 2, 2 * Real.sinh (d i j / 2) ^ 2]

lemma phTriEta_def (d : V → V → ℝ) (i j k : V) :
    phTriEta d i j k = ![2 * Real.sinh (d j k / 2) ^ 2, 2 * Real.sinh (d i k / 2) ^ 2,
      2 * Real.sinh (d i j / 2) ^ 2] := rfl

@[simp, grind =]
lemma phTriEta_zero (d : V → V → ℝ) (i j k : V) :
    phTriEta d i j k 0 = 2 * Real.sinh (d j k / 2) ^ 2 := rfl

@[simp, grind =]
lemma phTriEta_one (d : V → V → ℝ) (i j k : V) :
    phTriEta d i j k 1 = 2 * Real.sinh (d i k / 2) ^ 2 := rfl

@[simp, grind =]
lemma phTriEta_two (d : V → V → ℝ) (i j k : V) :
    phTriEta d i j k 2 = 2 * Real.sinh (d i j / 2) ^ 2 := rfl

/-- When the three edge lengths on `(i, j, k)` are strictly positive, `phTriEta d i j k` with
$\varepsilon \equiv 0$ satisfies `HyperTriStructCond`. -/
theorem hyperTriStructCond_zero_phTriEta {d : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j) :
    HyperTriStructCond (fun _ ↦ 0) (phTriEta d i j k) := by
  have hs0 : 0 < Real.sinh (d j k / 2) := Real.sinh_pos_iff.mpr (half_pos hdjk)
  have hs1 : 0 < Real.sinh (d i k / 2) := Real.sinh_pos_iff.mpr (half_pos hdik)
  have hs2 : 0 < Real.sinh (d i j / 2) := Real.sinh_pos_iff.mpr (half_pos hdij)
  refine HyperTriStructCond.of_mul_pos_and_face_nonneg (fun _ ↦ Or.inl rfl)
    (fun m ↦ ?_) (fun m ↦ ?_)
  · fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, phTriEta_zero,
      phTriEta_one, phTriEta_two, zero_mul, zero_add] <;> positivity
  · fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triNext_zero,
      triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two, phTriEta_zero,
      phTriEta_one, phTriEta_two, zero_mul, zero_add] <;> positivity

private lemma hyperCoshEdgeLen_zero_phTriEta_vec (d : V → V → ℝ) (w : Fin 3 → ℝ) (i j k : V) :
    hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d i j k) w 0 =
      Real.cosh (2 * Real.arsinh (Real.exp ((w 1 + w 2) / 2) * Real.sinh (d j k / 2))) ∧
    hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d i j k) w 1 =
      Real.cosh (2 * Real.arsinh (Real.exp ((w 0 + w 2) / 2) * Real.sinh (d i k / 2))) ∧
    hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d i j k) w 2 =
      Real.cosh (2 * Real.arsinh (Real.exp ((w 0 + w 1) / 2) * Real.sinh (d i j / 2))) := by
  have hc (a b s : ℝ) : 1 * 1 + 2 * s ^ 2 * Real.exp a * Real.exp b =
      Real.cosh (2 * Real.arsinh (Real.exp ((a + b) / 2) * s)) := by
    rw [cosh_two_mul_eq_one_add_two_sinh_sq, Real.sinh_arsinh, mul_pow, exp_half_sq,
      Real.exp_add]; ring
  refine ⟨?_, ?_, ?_⟩
  · simpa [hyperCoshEdgeLen_def] using hc (w 1) (w 2) (Real.sinh (d j k / 2))
  · simp only [hyperCoshEdgeLen_def, triNext_one, triPrev_one, hyperVertexCosh_zero,
      hyperVertexSinh_zero, phTriEta_one, ← hc (w 0) (w 2) (Real.sinh (d i k / 2))]
    ring
  · simpa [hyperCoshEdgeLen_def] using hc (w 0) (w 1) (Real.sinh (d i j / 2))

private lemma hyperEdgeLen_zero_phTriEta_vec {d : V → V → ℝ} {i j k : V}
    (hdjk : 0 ≤ d j k) (hdik : 0 ≤ d i k) (hdij : 0 ≤ d i j) (w : Fin 3 → ℝ) :
    hyperEdgeLen (fun _ ↦ 0) (phTriEta d i j k) w 0 =
      2 * Real.arsinh (Real.exp ((w 1 + w 2) / 2) * Real.sinh (d j k / 2)) ∧
    hyperEdgeLen (fun _ ↦ 0) (phTriEta d i j k) w 1 =
      2 * Real.arsinh (Real.exp ((w 0 + w 2) / 2) * Real.sinh (d i k / 2)) ∧
    hyperEdgeLen (fun _ ↦ 0) (phTriEta d i j k) w 2 =
      2 * Real.arsinh (Real.exp ((w 0 + w 1) / 2) * Real.sinh (d i j / 2)) := by
  obtain ⟨h0, h1, h2⟩ := hyperCoshEdgeLen_zero_phTriEta_vec d w i j k
  have hnn (a b x : ℝ) (hx : 0 ≤ x) :
      0 ≤ 2 * Real.arsinh (Real.exp ((a + b) / 2) * Real.sinh (x / 2)) :=
    mul_nonneg zero_le_two (arsinh_nonneg_iff.mpr
      (mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr (div_nonneg hx zero_le_two))))
  exact ⟨by rw [hyperEdgeLen_def, h0, Real.arcosh_cosh (hnn _ _ _ hdjk)],
    by rw [hyperEdgeLen_def, h1, Real.arcosh_cosh (hnn _ _ _ hdik)],
    by rw [hyperEdgeLen_def, h2, Real.arcosh_cosh (hnn _ _ _ hdij)]⟩

/-- Identification of `hyperCoshEdgeLen` for $\varepsilon \equiv 0$ and `phTriEta d i j k` at
`![u i, u j, u k]` with the hyperbolic cosines of `hyperConformalScale u d`. -/
theorem hyperCoshEdgeLen_zero_phTriEta (d : V → V → ℝ) (u : V → ℝ) (i j k : V) :
    hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] =
      ![Real.cosh (hyperConformalScale u d j k),
        Real.cosh (hyperConformalScale u d i k),
        Real.cosh (hyperConformalScale u d i j)] := by
  obtain ⟨h0, h1, h2⟩ := hyperCoshEdgeLen_zero_phTriEta_vec d ![u i, u j, u k] i j k
  ext m; fin_cases m
  · exact h0
  · exact h1
  · exact h2

/-- Identification of `hyperEdgeLen` for $\varepsilon \equiv 0$ and `phTriEta d i j k` at
`![u i, u j, u k]` with the scaled edge lengths `hyperConformalScale u d` on `(i, j, k)`. -/
theorem hyperEdgeLen_zero_phTriEta {d : V → V → ℝ} {i j k : V}
    (hdjk : 0 ≤ d j k) (hdik : 0 ≤ d i k) (hdij : 0 ≤ d i j) (u : V → ℝ) :
    hyperEdgeLen (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] =
      ![hyperConformalScale u d j k,
        hyperConformalScale u d i k,
        hyperConformalScale u d i j] := by
  obtain ⟨h0, h1, h2⟩ := hyperEdgeLen_zero_phTriEta_vec hdjk hdik hdij ![u i, u j, u k]
  ext m; fin_cases m
  · exact h0
  · exact h1
  · exact h2

/-- For positive initial edge lengths on `(i, j, k)`, single-triangle hyperbolic admissibility of
`![u i, u j, u k]` is equivalent to all three strict triangle inequalities for
`hyperConformalScale u d`. -/
theorem isHyperTriAdmissible_zero_phTriEta_iff {d : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j) (u : V → ℝ) :
    IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] ↔
      hyperConformalScale u d j k <
        hyperConformalScale u d i k + hyperConformalScale u d i j ∧
      hyperConformalScale u d i k <
        hyperConformalScale u d i j + hyperConformalScale u d j k ∧
      hyperConformalScale u d i j <
        hyperConformalScale u d j k + hyperConformalScale u d i k := by
  have hvalid : HyperParamValid (fun _ ↦ 0) ![u i, u j, u k] :=
    hyperParamValid_iff.mpr fun _ h ↦ absurd h zero_ne_one
  have hc := (hyperTriStructCond_zero_phTriEta hdjk hdik hdij).one_lt_hyperCoshEdgeLen hvalid
  have hlen := hyperEdgeLen_zero_phTriEta hdjk.le hdik.le hdij.le u
  rw [isHyperTriAdmissible_iff, and_iff_right hvalid, and_iff_right hc, hlen]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
  · rintro ⟨a0, a1, a2⟩ m
    fin_cases m <;> simpa

/-- Every triangle of a PH metric `d` on `T` is admissible at zero conformal factor. -/
theorem isHyperTriAdmissible_zero_of_isPHMetric {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d i j k)
      ![(0 : V → ℝ) i, (0 : V → ℝ) j, (0 : V → ℝ) k] := by
  rw [isHyperTriAdmissible_zero_phTriEta_iff (hd.pos_23 htri) (hd.pos_13 htri) (hd.pos_12 htri)]
  simp only [hyperConformalScale_zero]
  exact ⟨by rw [add_comm]; exact hd.triangle_ineq htri,
    by rw [hd.symm i j, hd.symm i k, add_comm]; exact hd.triangle_ineq htri.rot,
    by rw [hd.symm i k, hd.symm j k, add_comm]; exact hd.triangle_ineq htri.rot'⟩

/-- If `d₀` and `hyperConformalScale u d₀` are PH metrics on `T`, every triangle of `T` is
admissible at `u`. -/
theorem isHyperTriAdmissible_of_isPHMetric {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {u : V → ℝ}
    (hdu : IsPHMetric T (hyperConformalScale u d₀)) {i j k : V} (htri : IsTriangle T i j k) :
    IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] := by
  rw [isHyperTriAdmissible_zero_phTriEta_iff (hd₀.pos_23 htri) (hd₀.pos_13 htri) (hd₀.pos_12 htri)]
  exact ⟨by rw [add_comm]; exact hdu.triangle_ineq htri,
    by rw [hdu.symm i j, hdu.symm i k, add_comm]; exact hdu.triangle_ineq htri.rot,
    by rw [hdu.symm i k, hdu.symm j k, add_comm]; exact hdu.triangle_ineq htri.rot'⟩

/-- Hyperbolic cosine-law ratio
$(\cosh d_{ij} \cosh d_{ik} - \cosh d_{jk}) / (\sinh d_{ij} \sinh d_{ik})$ at vertex `i` opposite
edge `{j, k}`. -/
noncomputable def phCosAngle (d : V → V → ℝ) (i j k : V) : ℝ :=
  (Real.cosh (d i j) * Real.cosh (d i k) - Real.cosh (d j k)) /
    (Real.sinh (d i j) * Real.sinh (d i k))

lemma phCosAngle_def (d : V → V → ℝ) (i j k : V) :
    phCosAngle d i j k = (Real.cosh (d i j) * Real.cosh (d i k) - Real.cosh (d j k)) /
      (Real.sinh (d i j) * Real.sinh (d i k)) := rfl

/-- Interior angle $\theta_i^{jk} = \arccos(\mathrm{phCosAngle}\, d\, i\, j\, k)$ of a hyperbolic
triangle `(i, j, k)` at vertex `i`. -/
noncomputable def phTriAngle (d : V → V → ℝ) (i j k : V) : ℝ :=
  Real.arccos (phCosAngle d i j k)

lemma phTriAngle_def (d : V → V → ℝ) (i j k : V) :
    phTriAngle d i j k = Real.arccos (phCosAngle d i j k) := rfl

/-- Hyperbolic triangle area (Gauss–Bonnet angular defect)
$\pi - (\theta_i^{jk} + \theta_j^{ik} + \theta_k^{ij})$. -/
noncomputable def phTriArea (d : V → V → ℝ) (i j k : V) : ℝ :=
  Real.pi - (phTriAngle d i j k + phTriAngle d j i k + phTriAngle d k i j)

lemma phTriArea_def (d : V → V → ℝ) (i j k : V) :
    phTriArea d i j k = Real.pi - (phTriAngle d i j k + phTriAngle d j i k + phTriAngle d k i j) :=
  rfl

lemma phCosAngle_swap_23 {d : V → V → ℝ} {i j k : V} (hdjk : d j k = d k j) :
    phCosAngle d i j k = phCosAngle d i k j := by
  rw [phCosAngle_def, phCosAngle_def, hdjk]; ring

/-- Symmetry of `phTriAngle d i j k` in `(j, k)` whenever `d j k = d k j`. -/
theorem phTriAngle_swap_23 {d : V → V → ℝ} {i j k : V} (hdjk : d j k = d k j) :
    phTriAngle d i j k = phTriAngle d i k j := by
  rw [phTriAngle_def, phTriAngle_def, phCosAngle_swap_23 hdjk]

/-- Bridge from `phCosAngle (hyperConformalScale u d) i j k` to `hyperCosAngle` at vertex
`0 : Fin 3`. -/
theorem phCosAngle_hyperConformalScale_eq_hyperCosAngle {d : V → V → ℝ} {i j k : V}
    (hdjk : 0 ≤ d j k) (hdik : 0 ≤ d i k) (hdij : 0 ≤ d i j) (u : V → ℝ) :
    phCosAngle (hyperConformalScale u d) i j k =
      hyperCosAngle (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] 0 := by
  rw [hyperCosAngle_def, hyperEdgeLen_zero_phTriEta hdjk hdik hdij u, phCosAngle_def]
  simp only [triNext_zero, triPrev_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Bridge from `phTriAngle (hyperConformalScale u d) i j k` to `hyperAngle` at vertex
`0 : Fin 3`. -/
theorem phTriAngle_hyperConformalScale_eq_hyperAngle {d : V → V → ℝ} {i j k : V}
    (hdjk : 0 ≤ d j k) (hdik : 0 ≤ d i k) (hdij : 0 ≤ d i j) (u : V → ℝ) :
    phTriAngle (hyperConformalScale u d) i j k =
      hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] 0 := by
  rw [phTriAngle_def, hyperAngle_def,
    phCosAngle_hyperConformalScale_eq_hyperCosAngle hdjk hdik hdij u]

/-- Bridge from `phTriArea (hyperConformalScale u d) i j k` to `hyperArea` under symmetric
nonnegative initial edge lengths. -/
theorem phTriArea_hyperConformalScale_eq_hyperArea {d : V → V → ℝ}
    (hd_symm : ∀ a b : V, d a b = d b a) {i j k : V}
    (hdjk : 0 ≤ d j k) (hdik : 0 ≤ d i k) (hdij : 0 ≤ d i j) (u : V → ℝ) :
    phTriArea (hyperConformalScale u d) i j k =
      hyperArea (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] := by
  have hlen := hyperEdgeLen_zero_phTriEta hdjk hdik hdij u
  have h1 : phTriAngle (hyperConformalScale u d) j i k =
      hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] 1 := by
    rw [phTriAngle_def, hyperAngle_def, hyperCosAngle_def, hlen, phCosAngle_def,
      hyperConformalScale_symm hd_symm u j i]
    simp only [triNext_one, triPrev_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have h2 : phTriAngle (hyperConformalScale u d) k i j =
      hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] 2 := by
    rw [phTriAngle_def, hyperAngle_def, hyperCosAngle_def, hlen, phCosAngle_def,
      hyperConformalScale_symm hd_symm u k i, hyperConformalScale_symm hd_symm u k j]
    simp only [triNext_two, triPrev_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    congr 1; ring
  rw [phTriArea_def, hyperArea_def, Fin.sum_univ_three,
    phTriAngle_hyperConformalScale_eq_hyperAngle hdjk hdik hdij u, h1, h2]

/-- Specialization of `phTriAngle_hyperConformalScale_eq_hyperAngle` at `u = 0`. -/
theorem phTriAngle_eq_hyperAngle_zero {d : V → V → ℝ} {i j k : V}
    (hdjk : 0 ≤ d j k) (hdik : 0 ≤ d i k) (hdij : 0 ≤ d i j) :
    phTriAngle d i j k =
      hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![(0 : V → ℝ) i, (0 : V → ℝ) j, (0 : V → ℝ) k] 0 :=
  by simpa using phTriAngle_hyperConformalScale_eq_hyperAngle hdjk hdik hdij (0 : V → ℝ)

/-- Specialization of `phTriArea_hyperConformalScale_eq_hyperArea` at `u = 0`. -/
theorem phTriArea_eq_hyperArea_zero {d : V → V → ℝ} (hd_symm : ∀ a b : V, d a b = d b a)
    {i j k : V} (hdjk : 0 ≤ d j k) (hdik : 0 ≤ d i k) (hdij : 0 ≤ d i j) :
    phTriArea d i j k =
      hyperArea (fun _ ↦ 0) (phTriEta d i j k) ![(0 : V → ℝ) i, (0 : V → ℝ) j, (0 : V → ℝ) k] :=
  by simpa using phTriArea_hyperConformalScale_eq_hyperArea hd_symm hdjk hdik hdij (0 : V → ℝ)

/-- Every interior angle of a triangle under a PH metric is strictly positive. -/
theorem phTriAngle_pos {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    0 < phTriAngle d i j k := by
  rw [phTriAngle_eq_hyperAngle_zero (hd.pos_23 htri).le (hd.pos_13 htri).le (hd.pos_12 htri).le]
  exact hyperAngle_pos (isHyperTriAdmissible_zero_of_isPHMetric hd htri) 0

/-- Every interior angle of a triangle under a PH metric is strictly less than $\pi$. -/
theorem phTriAngle_lt_pi {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    phTriAngle d i j k < Real.pi := by
  rw [phTriAngle_eq_hyperAngle_zero (hd.pos_23 htri).le (hd.pos_13 htri).le (hd.pos_12 htri).le]
  exact hyperAngle_lt_pi (isHyperTriAdmissible_zero_of_isPHMetric hd htri) 0

/-- Every triangle under a PH metric has strictly positive hyperbolic area. -/
theorem phTriArea_pos {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    0 < phTriArea d i j k := by
  rw [phTriArea_eq_hyperArea_zero hd.symm (hd.pos_23 htri).le (hd.pos_13 htri).le
    (hd.pos_12 htri).le]
  exact hyperArea_pos (isHyperTriAdmissible_zero_of_isPHMetric hd htri)

/-- Gauss–Bonnet strict angle-sum inequality $\theta_i^{jk} + \theta_j^{ik} + \theta_k^{ij} < \pi$
for any triangle under a PH metric. -/
theorem phTriAngle_sum_lt_pi {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    phTriAngle d i j k + phTriAngle d j i k + phTriAngle d k i j < Real.pi := by
  have h := phTriArea_pos hd htri
  rw [phTriArea_def] at h
  linarith

/-- Cosine of `phTriAngle d i j k` recovers `phCosAngle d i j k` on any triangle under a PH
metric. -/
theorem cos_phTriAngle {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    Real.cos (phTriAngle d i j k) = phCosAngle d i j k := by
  have hadm := isHyperTriAdmissible_zero_of_isPHMetric hd htri
  have hc := phCosAngle_hyperConformalScale_eq_hyperCosAngle (hd.pos_23 htri).le
    (hd.pos_13 htri).le (hd.pos_12 htri).le (0 : V → ℝ)
  simp only [hyperConformalScale_zero] at hc
  rw [phTriAngle_eq_hyperAngle_zero (hd.pos_23 htri).le (hd.pos_13 htri).le (hd.pos_12 htri).le,
    hadm.cos_hyperAngle 0, ← hc]

/-! #### Combinatorial Curvature and Degree-Uniform Curvature Bounds -/

/-- Combinatorial Gaussian curvature of a PH metric `d` at vertex `i : V`:
$K_i = 2\pi - \frac{1}{2} \sum_{(j, k)} \theta_i^{jk}$ over oriented triangles `(i, j, k)` of
`T`. -/
noncomputable def hyperCombCurvature (T : AbstractSimplicialComplex V) (d : V → V → ℝ)
    (i : V) : ℝ :=
  2 * Real.pi - (1 / 2 : ℝ) *
    ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, phTriAngle d i p.1.1 p.1.2

lemma hyperCombCurvature_def (T : AbstractSimplicialComplex V) (d : V → V → ℝ) (i : V) :
    hyperCombCurvature T d i = 2 * Real.pi - (1 / 2 : ℝ) *
      ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, phTriAngle d i p.1.1 p.1.2 := rfl

private lemma finsum_oriented_triangles_eq_add_cyclic {T : AbstractSimplicialComplex V}
    (f : V → V → ℝ) {i : V} {m : ℕ} (hm : 3 ≤ m) (c : Fin m → V) (hc_inj : Function.Injective c)
    (hverts : (T.vertexLink i).vertices = Set.range c)
    (hadj : ∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s) :
    (∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, f p.1.1 p.1.2) =
      (∑ r : Fin m, f (c r) (c (cycNext (by omega) r))) +
        ∑ r : Fin m, f (c (cycNext (by omega) r)) (c r) := by
  classical
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0; let prv := cycPrev hm0
  have htri_fwd : ∀ r : Fin m, IsTriangle T i (c r) (c (nxt r)) := fun r ↦
    vertexLink_oneSkeleton_adj_iff_isTriangle.mp
      ((hadj r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (Or.inl rfl)))
  have hmem (p : {p : V × V // IsTriangle T i p.1 p.2}) :
      (∃ r : Fin m, p.1 = (c r, c (nxt r))) ∨ (∃ r : Fin m, p.1 = (c (nxt r), c r)) := by
    have hp := vertexLink_oneSkeleton_adj_iff_isTriangle.mpr p.2
    obtain ⟨r, hr⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hp.symm
    obtain ⟨s, hs⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hp
    rcases (cycAdj_iff_eq_next_or_prev hm0 r s).mp ((hadj r s).mp (hr ▸ hs ▸ hp)) with rfl | rfl
    · exact Or.inl ⟨r, Prod.ext hr.symm hs.symm⟩
    · exact Or.inr ⟨prv r, Prod.ext (by dsimp only [nxt, prv]; rw [cycNext_cycPrev, hr]) hs.symm⟩
  have hdisj (r s : Fin m) (heq : (c r, c (nxt r)) = (c (nxt s), c s)) : False :=
    cycPrev_ne_cycNext hm s <| by
      have h1 := hc_inj (congrArg Prod.fst heq); have h2 := hc_inj (congrArg Prod.snd heq)
      dsimp only [nxt] at h1 h2; rw [← h1, ← h2, cycPrev_cycNext]
  let e : Fin m ⊕ Fin m ≃ {p : V × V // IsTriangle T i p.1 p.2} :=
    ⟨Sum.elim (fun r ↦ ⟨(c r, c (nxt r)), htri_fwd r⟩) (fun r ↦ ⟨(c (nxt r), c r),
      (htri_fwd r).swap_23⟩), fun p ↦ if h : ∃ r : Fin m, p.1 = (c r, c (nxt r)) then
      Sum.inl h.choose else Sum.inr ((hmem p).resolve_left h).choose, fun x ↦ by
      rcases x with r | r <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs with hex
      · exact congrArg Sum.inl (hc_inj (congrArg Prod.fst hex.choose_spec).symm)
      · exact absurd ⟨r, rfl⟩ hex
      · exact absurd hex.choose_spec.symm (hdisj _ r)
      · exact congrArg Sum.inr (hc_inj (congrArg Prod.snd ((hmem ⟨(c (nxt r), c r),
          (htri_fwd r).swap_23⟩).resolve_left hex).choose_spec).symm),
     fun p ↦ Subtype.ext <| by dsimp only; split_ifs with h <;> [exact h.choose_spec.symm;
      exact ((hmem p).resolve_left h).choose_spec.symm]⟩
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  rfl

/-- Cyclic link-enumeration formula for `hyperCombCurvature` at an interior vertex `i`. -/
theorem hyperCombCurvature_eq_two_pi_sub_sum_cyclic {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} (hd_symm : ∀ a b : V, d a b = d b a) {i : V} {m : ℕ} (hm : 3 ≤ m)
    (c : Fin m → V) (hc_inj : Function.Injective c)
    (hverts : (T.vertexLink i).vertices = Set.range c)
    (hadj : ∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s) :
    hyperCombCurvature T d i =
      2 * Real.pi - ∑ r : Fin m, phTriAngle d i (c r) (c (cycNext (by omega) r)) := by
  rw [hyperCombCurvature_def,
    finsum_oriented_triangles_eq_add_cyclic (phTriAngle d i) hm c hc_inj hverts hadj,
    show (∑ r : Fin m, phTriAngle d i (c (cycNext (by omega) r)) (c r)) =
      ∑ r : Fin m, phTriAngle d i (c r) (c (cycNext (by omega) r)) from
      Finset.sum_congr rfl fun r _ ↦ phTriAngle_swap_23 (hd_symm _ _)]
  ring

private lemma hyperCombCurvature_two_sided_bounds {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d : V → V → ℝ} (hd : IsPHMetric T d) (i : V) :
    2 * Real.pi - (vertexDegree T i : ℝ) * Real.pi < hyperCombCurvature T d i ∧
      hyperCombCurvature T d i < 2 * Real.pi := by
  have hlink := hT.isLinkCycle i
  obtain ⟨c, hc_inj, hverts, hadj⟩ := hlink.exists_cyclic_enum
  have hm : 3 ≤ (T.vertexLink i).vertices.ncard := hlink.three_le_ncard_vertices
  have hm0 : 0 < (T.vertexLink i).vertices.ncard := by omega
  rw [hyperCombCurvature_eq_two_pi_sub_sum_cyclic hd.symm hm c hc_inj hverts hadj,
    vertexDegree_eq_vertexLink_ncard]
  have htri : ∀ r : Fin (T.vertexLink i).vertices.ncard,
      IsTriangle T i (c r) (c (cycNext hm0 r)) := fun r ↦
    vertexLink_oneSkeleton_adj_iff_isTriangle.mp
      ((hadj r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (Or.inl rfl)))
  have hne : (Finset.univ : Finset (Fin (T.vertexLink i).vertices.ncard)).Nonempty :=
    ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  have hsum_pos : 0 < ∑ r : Fin (T.vertexLink i).vertices.ncard,
      phTriAngle d i (c r) (c (cycNext hm0 r)) :=
    Finset.sum_pos (fun r _ ↦ phTriAngle_pos hd (htri r)) hne
  have hsum_lt : (∑ r : Fin (T.vertexLink i).vertices.ncard,
      phTriAngle d i (c r) (c (cycNext hm0 r))) <
      ((T.vertexLink i).vertices.ncard : ℝ) * Real.pi := by
    calc (∑ r : Fin (T.vertexLink i).vertices.ncard, phTriAngle d i (c r) (c (cycNext hm0 r)))
        < ∑ _r : Fin (T.vertexLink i).vertices.ncard, Real.pi :=
          Finset.sum_lt_sum_of_nonempty hne fun r _ ↦ phTriAngle_lt_pi hd (htri r)
      _ = ((T.vertexLink i).vertices.ncard : ℝ) * Real.pi := by simp [nsmul_eq_mul]
  exact ⟨by linarith, by linarith⟩

/-- Pointwise combinatorial curvature bound $|K_i| \le (2 + \deg(i))\pi$ on an infinitely
triangulated hyperbolic surface. -/
theorem abs_hyperCombCurvature_le {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d : V → V → ℝ} (hd : IsPHMetric T d) (i : V) :
    |hyperCombCurvature T d i| ≤ (2 + (vertexDegree T i : ℝ)) * Real.pi := by
  obtain ⟨hlow, hhigh⟩ := hyperCombCurvature_two_sided_bounds hT hd i
  have hdeg : (0 : ℝ) ≤ (vertexDegree T i : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]

/-- Uniform pairwise curvature-difference bound $|K_j - K_i| < \pi D$ whenever all vertex degrees
are at most `D`. -/
theorem abs_hyperCombCurvature_sub_lt {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d : V → V → ℝ} (hd : IsPHMetric T d) {D : ℕ}
    (hD : ∀ v : V, vertexDegree T v ≤ D) (i j : V) :
    |hyperCombCurvature T d j - hyperCombCurvature T d i| < Real.pi * (D : ℝ) := by
  obtain ⟨hi_low, hi_high⟩ := hyperCombCurvature_two_sided_bounds hT hd i
  obtain ⟨hj_low, hj_high⟩ := hyperCombCurvature_two_sided_bounds hT hd j
  have hDi : (vertexDegree T i : ℝ) * Real.pi ≤ (D : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD i)) Real.pi_pos.le
  have hDj : (vertexDegree T j : ℝ) * Real.pi ≤ (D : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD j)) Real.pi_pos.le
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

end PHMetricsAndCurvature

/-! ### 4. Yamabe Flow, Uniform Nondegeneracy, Short-Time Constants, and Extended Flow -/

section YamabeFlowsAndExtension

variable {V : Type*}

/-- Combinatorial Gaussian curvature $K_i(u)$ of the conformally scaled metric
`hyperConformalScale u d₀` at vertex `i`. -/
noncomputable def hyperCurvature (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ) (u : V → ℝ)
    (i : V) : ℝ :=
  hyperCombCurvature T (hyperConformalScale u d₀) i

lemma hyperCurvature_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ) (u : V → ℝ) (i : V) :
    hyperCurvature T d₀ u i = hyperCombCurvature T (hyperConformalScale u d₀) i := rfl

@[simp, grind =]
lemma hyperCurvature_zero (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ) (i : V) :
    hyperCurvature T d₀ 0 i = hyperCombCurvature T d₀ i := by
  rw [hyperCurvature_def, hyperConformalScale_zero]

/-- A time-dependent discrete conformal factor `u : ℝ → V → ℝ` is a solution of the hyperbolic
combinatorial Yamabe flow on `[0, T₁]` with background metric `d₀` and initial value `u0` if
`hyperConformalScale (u t) d₀` is a PH metric on `T` for all `t ∈ [0, T₁]`, each vertex coordinate
satisfies $\frac{du_i}{dt} = -K_i(u)$ within `[0, T₁]`, and `u 0 = u0` pointwise. -/
def IsHyperYamabeFlowSol (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ) (u0 : V → ℝ)
    (T₁ : ℝ) (u : ℝ → V → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T₁, IsPHMetric T (hyperConformalScale (u t) d₀)) ∧
    (∀ i : V, ∀ t ∈ Set.Icc 0 T₁,
      HasDerivWithinAt (fun s ↦ u s i) (-hyperCurvature T d₀ (u t) i) (Set.Icc 0 T₁) t) ∧
    ∀ i : V, u 0 i = u0 i

lemma isHyperYamabeFlowSol_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ) (u0 : V → ℝ)
    (T₁ : ℝ) (u : ℝ → V → ℝ) :
    IsHyperYamabeFlowSol T d₀ u0 T₁ u ↔
      (∀ t ∈ Set.Icc 0 T₁, IsPHMetric T (hyperConformalScale (u t) d₀)) ∧
        (∀ i : V, ∀ t ∈ Set.Icc 0 T₁,
          HasDerivWithinAt (fun s ↦ u s i) (-hyperCurvature T d₀ (u t) i) (Set.Icc 0 T₁) t) ∧
        ∀ i : V, u 0 i = u0 i := Iff.rfl

@[simp, grind =]
lemma isHyperYamabeFlowSol_iff {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ} {u0 : V → ℝ}
    {T₁ : ℝ} {u : ℝ → V → ℝ} :
    IsHyperYamabeFlowSol T d₀ u0 T₁ u ↔
      (∀ t ∈ Set.Icc 0 T₁, IsPHMetric T (hyperConformalScale (u t) d₀)) ∧
        (∀ i : V, ∀ t ∈ Set.Icc 0 T₁,
          HasDerivWithinAt (fun s ↦ u s i) (-hyperCurvature T d₀ (u t) i) (Set.Icc 0 T₁) t) ∧
        ∀ i : V, u 0 i = u0 i := Iff.rfl

/-- Zero-initial-data normalization equivalence: `u` solves the hyperbolic combinatorial Yamabe
flow with background metric `d₀` and initial value `u0` on `[0, T₁]` if and only if
`fun t i ↦ u t i - u0 i` solves the flow with background metric `hyperConformalScale u0 d₀` and
initial value `0` on `[0, T₁]`. -/
theorem isHyperYamabeFlowSol_sub_iff {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    {u0 : V → ℝ} {T₁ : ℝ} {u : ℝ → V → ℝ} :
    IsHyperYamabeFlowSol T d₀ u0 T₁ u ↔
      IsHyperYamabeFlowSol T (hyperConformalScale u0 d₀) 0 T₁ (fun t i ↦ u t i - u0 i) := by
  have hscale : ∀ t : ℝ,
      hyperConformalScale (fun i ↦ u t i - u0 i) (hyperConformalScale u0 d₀) =
        hyperConformalScale (u t) d₀ := fun t ↦ by
    rw [hyperConformalScale_hyperConformalScale]
    congr 1; ext i; exact sub_add_cancel (u t i) (u0 i)
  have hcurv : ∀ (t : ℝ) (i : V),
      hyperCurvature T (hyperConformalScale u0 d₀) (fun j ↦ u t j - u0 j) i =
        hyperCurvature T d₀ (u t) i := fun t i ↦ by
    rw [hyperCurvature_def, hyperCurvature_def, hscale t]
  rw [isHyperYamabeFlowSol_def, isHyperYamabeFlowSol_def]
  refine and_congr (forall₂_congr fun t _ ↦ by rw [hscale t])
    (and_congr (forall_congr' fun i ↦ forall₂_congr fun t _ ↦ ?_)
      (forall_congr' fun i ↦ by simp [sub_eq_zero]))
  rw [hcurv t i]
  exact ⟨fun h ↦ h.sub_const (u0 i), fun h ↦ by
    simpa only [sub_add_cancel] using h.add_const (u0 i)⟩

/-! #### Uniform Nondegeneracy and Explicit Short-Time Constants -/

/-- A PH metric `d` on `T` is `ε`-uniformly nondegenerate if `0 < ε` and every interior angle of
every triangle in `T` is at least `ε`. -/
def IsHyperUniformlyNondegenerate (T : AbstractSimplicialComplex V) (d : V → V → ℝ) (ε : ℝ) :
    Prop :=
  IsPHMetric T d ∧ 0 < ε ∧ ∀ i j k : V, IsTriangle T i j k → ε ≤ phTriAngle d i j k

lemma isHyperUniformlyNondegenerate_def (T : AbstractSimplicialComplex V) (d : V → V → ℝ)
    (ε : ℝ) :
    IsHyperUniformlyNondegenerate T d ε ↔
      IsPHMetric T d ∧ 0 < ε ∧ ∀ i j k : V, IsTriangle T i j k → ε ≤ phTriAngle d i j k := Iff.rfl

@[simp, grind =]
lemma isHyperUniformlyNondegenerate_iff {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    {ε : ℝ} :
    IsHyperUniformlyNondegenerate T d ε ↔
      IsPHMetric T d ∧ 0 < ε ∧ ∀ i j k : V, IsTriangle T i j k → ε ≤ phTriAngle d i j k := Iff.rfl

/-- Equivalence of `IsHyperUniformlyNondegenerate` with the lower bound
`ε ≤ min θ_i^{jk} (min θ_j^{ik} θ_k^{ij})` on all three interior angles of every triangle. -/
theorem isHyperUniformlyNondegenerate_iff_min {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    {ε : ℝ} :
    IsHyperUniformlyNondegenerate T d ε ↔ IsPHMetric T d ∧ 0 < ε ∧
      ∀ i j k : V, IsTriangle T i j k →
        ε ≤ min (phTriAngle d i j k) (min (phTriAngle d j i k) (phTriAngle d k i j)) := by
  rw [isHyperUniformlyNondegenerate_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i j k htri ↦ ?_,
    fun h i j k htri ↦ le_trans (h i j k htri) (min_le_left _ _)⟩
  exact le_min (h i j k htri) (le_min (h j i k htri.swap_12) (h k i j htri.rot'))

/-- Monotonicity of `IsHyperUniformlyNondegenerate` under decreasing positive angle thresholds
`0 < ε₁ ≤ ε₂`. -/
theorem IsHyperUniformlyNondegenerate.mono {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) (h : IsHyperUniformlyNondegenerate T d ε₂) :
    IsHyperUniformlyNondegenerate T d ε₁ :=
  ⟨h.1, hε₁, fun i j k htri ↦ le_trans hle (h.2.2 i j k htri)⟩

/-- On any infinitely triangulated surface, an `ε`-uniformly nondegenerate PH metric satisfies
`ε < π / 3`. -/
theorem lt_pi_div_three_of_isHyperUniformlyNondegenerate {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d : V → V → ℝ} {ε : ℝ}
    (h : IsHyperUniformlyNondegenerate T d ε) : ε < Real.pi / 3 := by
  obtain ⟨i⟩ := hT.nonempty
  obtain ⟨m, hm, c, _, _, _, _, htri_c⟩ := exists_cyclic_enum_triangles (hT.isLinkCycle i)
  have htri := htri_c ⟨0, by omega⟩
  have hsum := phTriAngle_sum_lt_pi h.1 htri
  have h1 := h.2.2 _ _ _ htri
  have h2 := h.2.2 _ _ _ htri.swap_12
  have h3 := h.2.2 _ _ _ htri.rot'
  linarith

/-- Explicit conformal-factor $L^\infty$ radius $\delta_0(\varepsilon) > 0$ ensuring angle
variation at most $\varepsilon / 8$ on any $\varepsilon$-nondegenerate hyperbolic triangle. -/
noncomputable def yamabeAngleDelta (ε : ℝ) : ℝ :=
  if 0 < ε ∧ ε < Real.pi / 3 then
    (1 / 4 : ℝ) * Real.log (1 + Real.sin ε ^ 6 / 10 * (1 - Real.cos (ε / 8)))
  else 1

lemma yamabeAngleDelta_def (ε : ℝ) :
    yamabeAngleDelta ε = if 0 < ε ∧ ε < Real.pi / 3 then
      (1 / 4 : ℝ) * Real.log (1 + Real.sin ε ^ 6 / 10 * (1 - Real.cos (ε / 8)))
    else 1 := rfl

lemma yamabeAngleDelta_of_mem_Ioo {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < Real.pi / 3) :
    yamabeAngleDelta ε =
      (1 / 4 : ℝ) * Real.log (1 + Real.sin ε ^ 6 / 10 * (1 - Real.cos (ε / 8))) :=
  ite_eq_left ⟨hε0, hεπ⟩

/-- Positivity of `yamabeAngleDelta ε` for every `ε : ℝ`. -/
theorem yamabeAngleDelta_pos (ε : ℝ) : 0 < yamabeAngleDelta ε := by
  rw [yamabeAngleDelta_def]
  split_ifs with h
  · have hsin : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [Real.pi_pos, h.2])
    have hcos_lt : Real.cos (ε / 8) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by linarith [h.1], by linarith [Real.pi_pos, h.2]⟩ (by linarith [h.1])
    have hsub : 0 < 1 - Real.cos (ε / 8) := sub_pos.mpr hcos_lt
    have hprod : 0 < Real.sin ε ^ 6 / 10 * (1 - Real.cos (ε / 8)) := by positivity
    exact mul_pos (by positivity) (Real.log_pos (by linarith))
  · exact zero_lt_one

/-- Explicit short-time existence and uniqueness horizon
$T_0(\varepsilon, D) = \delta_0(\varepsilon) / ((2 + D)\pi)$. -/
noncomputable def yamabeShortTime (ε : ℝ) (D : ℕ) : ℝ :=
  yamabeAngleDelta ε / ((2 + (D : ℝ)) * Real.pi)

lemma yamabeShortTime_def (ε : ℝ) (D : ℕ) :
    yamabeShortTime ε D = yamabeAngleDelta ε / ((2 + (D : ℝ)) * Real.pi) := rfl

/-- Positivity of `yamabeShortTime ε D` for every `ε : ℝ` and `D : ℕ`. -/
theorem yamabeShortTime_pos (ε : ℝ) (D : ℕ) : 0 < yamabeShortTime ε D :=
  div_pos (yamabeAngleDelta_pos ε) (mul_pos (by positivity) Real.pi_pos)

/-! #### Admissible Space, Extended Angles, Generalized PH Metrics, and Extended Yamabe Flow -/

/-- Single-triangle admissible space $\Omega_{ijk}^H(d_0) \subseteq \mathbb{R}^3$ of conformal
factor triples `w = (w 0, w 1, w 2)` at `(i, j, k)` whose scaled hyperbolic edge lengths satisfy
all three strict triangle inequalities. -/
def phTriAdmissibleSpace (d₀ : V → V → ℝ) (i j k : V) : Set (Fin 3 → ℝ) :=
  {w : Fin 3 → ℝ |
    let dij := 2 * Real.arsinh (Real.exp ((w 0 + w 1) / 2) * Real.sinh (d₀ i j / 2))
    let dik := 2 * Real.arsinh (Real.exp ((w 0 + w 2) / 2) * Real.sinh (d₀ i k / 2))
    let djk := 2 * Real.arsinh (Real.exp ((w 1 + w 2) / 2) * Real.sinh (d₀ j k / 2))
    djk < dij + dik ∧ dik < dij + djk ∧ dij < dik + djk}

lemma phTriAdmissibleSpace_def (d₀ : V → V → ℝ) (i j k : V) :
    phTriAdmissibleSpace d₀ i j k = {w : Fin 3 → ℝ |
      let dij := 2 * Real.arsinh (Real.exp ((w 0 + w 1) / 2) * Real.sinh (d₀ i j / 2))
      let dik := 2 * Real.arsinh (Real.exp ((w 0 + w 2) / 2) * Real.sinh (d₀ i k / 2))
      let djk := 2 * Real.arsinh (Real.exp ((w 1 + w 2) / 2) * Real.sinh (d₀ j k / 2))
      djk < dij + dik ∧ dik < dij + djk ∧ dij < dik + djk} := rfl

lemma vec_mem_phTriAdmissibleSpace_iff {d₀ : V → V → ℝ} {u : V → ℝ} {i j k : V} :
    ![u i, u j, u k] ∈ phTriAdmissibleSpace d₀ i j k ↔
      hyperConformalScale u d₀ j k <
        hyperConformalScale u d₀ i j + hyperConformalScale u d₀ i k ∧
      hyperConformalScale u d₀ i k <
        hyperConformalScale u d₀ i j + hyperConformalScale u d₀ j k ∧
      hyperConformalScale u d₀ i j <
        hyperConformalScale u d₀ i k + hyperConformalScale u d₀ j k := Iff.rfl

/-- Under positive initial edge lengths on `(i, j, k)`, `phTriAdmissibleSpace d₀ i j k` coincides
with `hyperUAdm (fun _ ↦ 0) (phTriEta d₀ i j k)`. -/
@[simp]
theorem phTriAdmissibleSpace_eq_hyperUAdm {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) :
    phTriAdmissibleSpace d₀ i j k = hyperUAdm (fun _ ↦ 0) (phTriEta d₀ i j k) := by
  ext w
  rw [phTriAdmissibleSpace_def, Set.mem_ofPred_eq, mem_hyperUAdm_iff, isHyperTriAdmissible_iff]
  have hvalid : HyperParamValid (fun _ ↦ 0) w :=
    hyperParamValid_iff.mpr fun _ h ↦ absurd h zero_ne_one
  have hc := (hyperTriStructCond_zero_phTriEta hdjk hdik hdij).one_lt_hyperCoshEdgeLen hvalid
  obtain ⟨h0, h1, h2⟩ := hyperEdgeLen_zero_phTriEta_vec hdjk.le hdik.le hdij.le w
  rw [and_iff_right hvalid, and_iff_right hc]
  constructor
  · rintro ⟨a0, a1, a2⟩ m
    fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triNext_zero,
      triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two, h0, h1, h2] <;> linarith
  · intro h
    have b0 := h 0; have b1 := h 1; have b2 := h 2
    simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two,
      h0, h1, h2] at b0 b1 b2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Continuous extension $\widetilde{\theta}_i^{jk}(u)$ of the hyperbolic interior angle at vertex
`i` opposite edge `{j, k}`, taking values in `[0, π]`. -/
noncomputable def phTriAngleExt (d₀ : V → V → ℝ) (u : V → ℝ) (i j k : V) : ℝ :=
  hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] 0

lemma phTriAngleExt_def (d₀ : V → V → ℝ) (u : V → ℝ) (i j k : V) :
    phTriAngleExt d₀ u i j k =
      hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] 0 := rfl

/-- Symmetry of `phTriAngleExt d₀ u i j k` in `(j, k)` whenever `d₀ j k = d₀ k j`. -/
theorem phTriAngleExt_swap_23 {d₀ : V → V → ℝ} (u : V → ℝ) {i j k : V} (hdjk : d₀ j k = d₀ k j) :
    phTriAngleExt d₀ u i j k = phTriAngleExt d₀ u i k j := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hσ0 : σ 0 = 0 := by decide
  have hε : ((fun _ : Fin 3 ↦ (0 : ℝ)) ∘ σ) = fun _ ↦ 0 := rfl
  have hη : phTriEta d₀ i j k ∘ σ = phTriEta d₀ i k j := by
    ext m; fin_cases m
    · change phTriEta d₀ i j k (σ 0) = phTriEta d₀ i k j 0
      rw [hσ0, phTriEta_zero, phTriEta_zero, hdjk]
    · rfl
    · rfl
  have hu : (![u i, u j, u k] ∘ σ) = ![u i, u k, u j] := by
    ext m; fin_cases m <;> rfl
  calc phTriAngleExt d₀ u i j k
      = hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] (σ 0) := by
          rw [phTriAngleExt_def, hσ0]
    _ = hyperAngleExt ((fun _ ↦ 0) ∘ σ) (phTriEta d₀ i j k ∘ σ) (![u i, u j, u k] ∘ σ) 0 :=
          (hyperAngleExt_perm σ _ _ _ 0).symm
    _ = phTriAngleExt d₀ u i k j := by
          rw [hε, hη, hu, phTriAngleExt_def]

/-- Every extended interior angle `phTriAngleExt d₀ u i j k` lies in `[0, π]`. -/
theorem phTriAngleExt_mem_Icc (d₀ : V → V → ℝ) (u : V → ℝ) (i j k : V) :
    phTriAngleExt d₀ u i j k ∈ Set.Icc 0 Real.pi :=
  hyperAngleExt_mem_Icc _ _ _ 0

/-- On an admissible configuration `![u i, u j, u k]`, `phTriAngleExt` agrees with the interior
angle `phTriAngle (hyperConformalScale u d₀) i j k`. -/
theorem phTriAngleExt_of_admissible {d₀ : V → V → ℝ} {u : V → ℝ} {i j k : V}
    (hdjk : 0 ≤ d₀ j k) (hdik : 0 ≤ d₀ i k) (hdij : 0 ≤ d₀ i j)
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
    phTriAngleExt d₀ u i j k = phTriAngle (hyperConformalScale u d₀) i j k := by
  rw [phTriAngleExt_def, hyperAngleExt_of_admissible hadm 0,
    phTriAngle_hyperConformalScale_eq_hyperAngle hdjk hdik hdij u]

/-- An edge-length function `d : V → V → ℝ` on `T` is a generalized PH metric if it is symmetric,
strictly positive on $1$-skeleton edges, and violates the strict triangle inequality
($d_{ij} + d_{ik} \le d_{jk}$) on at least one triangle `{i, j, k}` of `T`. -/
def IsGeneralizedPHMetric (T : AbstractSimplicialComplex V) (d : V → V → ℝ) : Prop :=
  (∀ i j : V, d i j = d j i) ∧ (∀ i j : V, T.oneSkeleton.Adj i j → 0 < d i j) ∧
    ∃ i j k : V, IsTriangle T i j k ∧ d i j + d i k ≤ d j k

lemma isGeneralizedPHMetric_def (T : AbstractSimplicialComplex V) (d : V → V → ℝ) :
    IsGeneralizedPHMetric T d ↔ (∀ i j : V, d i j = d j i) ∧
      (∀ i j : V, T.oneSkeleton.Adj i j → 0 < d i j) ∧
      ∃ i j k : V, IsTriangle T i j k ∧ d i j + d i k ≤ d j k := Iff.rfl

@[simp, grind =]
lemma isGeneralizedPHMetric_iff {T : AbstractSimplicialComplex V} {d : V → V → ℝ} :
    IsGeneralizedPHMetric T d ↔ (∀ i j : V, d i j = d j i) ∧
      (∀ i j : V, T.oneSkeleton.Adj i j → 0 < d i j) ∧
      ∃ i j k : V, IsTriangle T i j k ∧ d i j + d i k ≤ d j k := Iff.rfl

/-- Generalized combinatorial Gaussian curvature $\widetilde{K}_i(u)$ associated with background
metric `d₀` at vertex `i : V`. -/
noncomputable def extHyperCurvature (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : V → ℝ) (i : V) : ℝ :=
  2 * Real.pi - (1 / 2 : ℝ) *
    ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, phTriAngleExt d₀ u i p.1.1 p.1.2

lemma extHyperCurvature_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ) (u : V → ℝ)
    (i : V) :
    extHyperCurvature T d₀ u i = 2 * Real.pi - (1 / 2 : ℝ) *
      ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, phTriAngleExt d₀ u i p.1.1 p.1.2 := rfl

/-- Cyclic link-enumeration formula for `extHyperCurvature` at an interior vertex `i`. -/
theorem extHyperCurvature_eq_two_pi_sub_sum_cyclic {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} (hd₀_symm : ∀ a b : V, d₀ a b = d₀ b a) (u : V → ℝ) {i : V} {m : ℕ}
    (hm : 3 ≤ m) (c : Fin m → V) (hc_inj : Function.Injective c)
    (hverts : (T.vertexLink i).vertices = Set.range c)
    (hadj : ∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s) :
    extHyperCurvature T d₀ u i =
      2 * Real.pi - ∑ r : Fin m, phTriAngleExt d₀ u i (c r) (c (cycNext (by omega) r)) := by
  rw [extHyperCurvature_def,
    finsum_oriented_triangles_eq_add_cyclic (phTriAngleExt d₀ u i) hm c hc_inj hverts hadj,
    show (∑ r : Fin m, phTriAngleExt d₀ u i (c (cycNext (by omega) r)) (c r)) =
      ∑ r : Fin m, phTriAngleExt d₀ u i (c r) (c (cycNext (by omega) r)) from
      Finset.sum_congr rfl fun r _ ↦ phTriAngleExt_swap_23 u (hd₀_symm _ _)]
  ring

/-- Global pointwise bound $|\widetilde{K}_i(u)| \le (2 + \deg(i))\pi$ on an infinitely
triangulated surface, valid for every generalized conformal factor `u : V → ℝ`. -/
theorem abs_extHyperCurvature_le {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (u : V → ℝ) (i : V) :
    |extHyperCurvature T d₀ u i| ≤ (2 + (vertexDegree T i : ℝ)) * Real.pi := by
  have hlink := hT.isLinkCycle i
  obtain ⟨c, hc_inj, hverts, hadj⟩ := hlink.exists_cyclic_enum
  have hm : 3 ≤ (T.vertexLink i).vertices.ncard := hlink.three_le_ncard_vertices
  have hm0 : 0 < (T.vertexLink i).vertices.ncard := by omega
  rw [extHyperCurvature_def,
    finsum_oriented_triangles_eq_add_cyclic (phTriAngleExt d₀ u i) hm c hc_inj hverts hadj,
    vertexDegree_eq_vertexLink_ncard]
  have hs1_nn : 0 ≤ ∑ r : Fin (T.vertexLink i).vertices.ncard,
      phTriAngleExt d₀ u i (c r) (c (cycNext hm0 r)) :=
    Finset.sum_nonneg fun r _ ↦ (phTriAngleExt_mem_Icc d₀ u i _ _).1
  have hs2_nn : 0 ≤ ∑ r : Fin (T.vertexLink i).vertices.ncard,
      phTriAngleExt d₀ u i (c (cycNext hm0 r)) (c r) :=
    Finset.sum_nonneg fun r _ ↦ (phTriAngleExt_mem_Icc d₀ u i _ _).1
  have hs1_le : (∑ r : Fin (T.vertexLink i).vertices.ncard,
      phTriAngleExt d₀ u i (c r) (c (cycNext hm0 r))) ≤
      ((T.vertexLink i).vertices.ncard : ℝ) * Real.pi := by
    calc (∑ r : Fin (T.vertexLink i).vertices.ncard,
        phTriAngleExt d₀ u i (c r) (c (cycNext hm0 r)))
        ≤ ∑ _r : Fin (T.vertexLink i).vertices.ncard, Real.pi :=
          Finset.sum_le_sum fun r _ ↦ (phTriAngleExt_mem_Icc d₀ u i _ _).2
      _ = ((T.vertexLink i).vertices.ncard : ℝ) * Real.pi := by simp [nsmul_eq_mul]
  have hs2_le : (∑ r : Fin (T.vertexLink i).vertices.ncard,
      phTriAngleExt d₀ u i (c (cycNext hm0 r)) (c r)) ≤
      ((T.vertexLink i).vertices.ncard : ℝ) * Real.pi := by
    calc (∑ r : Fin (T.vertexLink i).vertices.ncard,
        phTriAngleExt d₀ u i (c (cycNext hm0 r)) (c r))
        ≤ ∑ _r : Fin (T.vertexLink i).vertices.ncard, Real.pi :=
          Finset.sum_le_sum fun r _ ↦ (phTriAngleExt_mem_Icc d₀ u i _ _).2
      _ = ((T.vertexLink i).vertices.ncard : ℝ) * Real.pi := by simp [nsmul_eq_mul]
  have hdeg : (0 : ℝ) ≤ ((T.vertexLink i).vertices.ncard : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]

/-- Whenever `d₀` and `hyperConformalScale u d₀` are PH metrics on `T`, the extended curvature
`extHyperCurvature T d₀ u` coincides with `hyperCurvature T d₀ u`. -/
theorem extHyperCurvature_eq_hyperCurvature {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {u : V → ℝ}
    (hdu : IsPHMetric T (hyperConformalScale u d₀)) (i : V) :
    extHyperCurvature T d₀ u i = hyperCurvature T d₀ u i := by
  rw [extHyperCurvature_def, hyperCurvature_def, hyperCombCurvature_def]
  congr 2
  exact finsum_congr fun p ↦ phTriAngleExt_of_admissible (hd₀.pos_23 p.2).le (hd₀.pos_13 p.2).le
    (hd₀.pos_12 p.2).le (isHyperTriAdmissible_of_isPHMetric hd₀ hdu p.2)

/-- A time-dependent discrete conformal factor `u : ℝ → V → ℝ` is a global solution on `[0, ∞)` of
the extended hyperbolic combinatorial Yamabe flow associated with `d₀` if each vertex coordinate
satisfies $\frac{du_i}{dt} = -\widetilde{K}_i(u)$ within `[0, ∞)` for all `t ≥ 0`. -/
def IsExtHyperYamabeFlowGlobalSol (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : ℝ → V → ℝ) : Prop :=
  ∀ i : V, ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt (fun s ↦ u s i) (-extHyperCurvature T d₀ (u t) i) (Set.Ici 0) t

lemma isExtHyperYamabeFlowGlobalSol_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : ℝ → V → ℝ) :
    IsExtHyperYamabeFlowGlobalSol T d₀ u ↔ ∀ i : V, ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ u s i) (-extHyperCurvature T d₀ (u t) i) (Set.Ici 0) t := Iff.rfl

@[simp, grind =]
lemma isExtHyperYamabeFlowGlobalSol_iff {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    {u : ℝ → V → ℝ} :
    IsExtHyperYamabeFlowGlobalSol T d₀ u ↔ ∀ i : V, ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ u s i) (-extHyperCurvature T d₀ (u t) i) (Set.Ici 0) t := Iff.rfl

/-- A time-dependent discrete conformal factor `u : ℝ → V → ℝ` is a global solution on `[0, ∞)` of
the extended hyperbolic combinatorial Yamabe flow with background metric `d₀` and initial value
`u0` if it satisfies `IsExtHyperYamabeFlowGlobalSol T d₀ u` and `u 0 = u0`. -/
def IsExtHyperYamabeFlowSol (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ) (u0 : V → ℝ)
    (u : ℝ → V → ℝ) : Prop :=
  IsExtHyperYamabeFlowGlobalSol T d₀ u ∧ u 0 = u0

lemma isExtHyperYamabeFlowSol_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u0 : V → ℝ) (u : ℝ → V → ℝ) :
    IsExtHyperYamabeFlowSol T d₀ u0 u ↔ IsExtHyperYamabeFlowGlobalSol T d₀ u ∧ u 0 = u0 := Iff.rfl

@[simp, grind =]
lemma isExtHyperYamabeFlowSol_iff {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    {u0 : V → ℝ} {u : ℝ → V → ℝ} :
    IsExtHyperYamabeFlowSol T d₀ u0 u ↔ IsExtHyperYamabeFlowGlobalSol T d₀ u ∧ u 0 = u0 := Iff.rfl

end YamabeFlowsAndExtension

end DiscreteConformal
