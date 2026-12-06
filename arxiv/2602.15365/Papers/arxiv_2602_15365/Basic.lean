module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Bennouna, Amine Bennouna, Saurabh
   Amin, Asuman Ozdaglar, "Data Informativeness in Linear Optimization under Uncertainty",
   arXiv:2602.15365v1, https://arxiv.org/abs/2602.15365. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.Geometry.Convex.Cone.Pointed

import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Foundations for Data Informativeness in Linear Optimization under Uncertainty

Core geometric, polyhedral, and linear-programming definitions and foundational lemmas for
decision-focused data sufficiency in standard-form linear optimization:

1. **Standard-form bounded polyhedra**: `stdPolyhedron`, bridges to
   `LinearProgramming.IsPrimalFeasible`, `TauCeti.IsConvexPolyhedron`,
   `Convex.IsCompactPolyhedron`, and `Convex.IsPolytope`, together with the active-coordinate
   subspace `activeCoordSpan` and matrix kernel `matKerSubmodule`.
2. **Optimal solution sets and dataset sufficiency**: `optimalSet`, bridge to
   `Convex.supportFaceSet`, `IsSufficientTuple`, `IsSufficientDataset`, and the orthogonal
   projection characterization (`isSufficientDataset_iff_proj`, `isSufficientTuple_iff_proj`).
3. **Relative openness and affine hulls**: `IsRelativelyOpen`, equivalence with
   `intrinsicInterior ℝ`, neighborhood ball characterization, and basepoint translation of
   `vectorSpan ℝ`.
4. **Feasible and extreme directions, optimality cones, and reachable solutions**:
   `feasibleDirs`, `feasibleCone`, `extremalDirs`, `optCone`, `optConeFace`,
   `relevantExtremalDirs`, `reachableSols`, finite conic generation of feasible directions
   (`feasibleCone_fg`, `feasibleCone_salient`, `isExtremalRayGen_feasibleCone_iff`,
   `feasibleDirs_eq_hull_extremalDirs`), cone equivalence (`cone_equivalence`),
   unique-minimizer cost vectors (`exists_unique_argmin`), and spanning of the active kernel
   subspace by feasible and extreme directions (`feasibleDirs_span_eq`, `extremalDirs_span_eq`).

## Source correspondence

Source: `OR_arxiv-4.tex` (`arXiv:2602.15365v1`).
- Problem formulation and sufficiency (Section 2 `\label{sec:problem-formulation}`,
  Definition 1 `\label{def:sufficient}`, Proposition 2 `\label{prop:sufficient:projections}`,
  Appendix A.2): `stdPolyhedron`, `optimalSet`, `IsSufficientTuple`, `IsSufficientDataset`,
  `isSufficientDataset_iff_proj`, `isSufficientTuple_iff_proj`.
- Active coordinates and feasible/extreme directions (Sections 3.1–3.2, Definition 2,
  Proposition 4 `\label{feasible directions polyhedral cone}`,
  Appendix B.2, Appendix F Lemma 11 `\label{lemma:feasible directions in general polyhedron}`):
  `activeIndices`, `activeCoordSpan`, `matKerSubmodule`, `feasibleDirs`, `feasibleCone`,
  `feasibleDirs_stdPolyhedron_iff`, `extremalDirs`, `feasibleCone_fg`, `feasibleCone_salient`,
  `isExtremalRayGen_feasibleCone_iff`, `feasibleDirs_eq_hull_extremalDirs`,
  `feasibleDirs_span_eq`, `extremalDirs_span_eq`.
- Optimality cones, faces, relative openness, relevant extreme directions, and reachable solutions
  (Sections 3.2–3.3, Proposition 5 `\label{optimality cone def}`, Definitions 3–6, Appendix A.1
  Lemma 4 `\label{existence of unique argmin}`, Appendix B.3, Appendix F Lemma 10
  `\label{cone equivalence}`): `optCone`, `optConeFace`, `IsRelativelyOpen`,
  `relevantExtremalDirs`, `reachableSols`, `cone_equivalence`, `exists_unique_argmin`.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix Pointwise InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2602_15365

/-! ### 1. Standard-form polyhedron and active-coordinate kernel subspace -/

section StandardPolyhedron

/-- Standard-form LP feasible polyhedron `{x | A *ᵥ x.ofLp = b ∧ ∀ i, 0 ≤ x i}` in
`EuclideanSpace ℝ (Fin d)`. -/
def stdPolyhedron {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | A *ᵥ x.ofLp = b ∧ ∀ i, 0 ≤ x i}

/-- Definitional unfolding of `stdPolyhedron`. -/
theorem stdPolyhedron_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    stdPolyhedron A b = {x | A *ᵥ x.ofLp = b ∧ ∀ i, 0 ≤ x i} := rfl

/-- Membership characterization for `stdPolyhedron`. -/
@[simp, grind =]
theorem mem_stdPolyhedron_iff {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ stdPolyhedron A b ↔ A *ᵥ x.ofLp = b ∧ ∀ i, 0 ≤ x i := Iff.rfl

/-- Bridge between `stdPolyhedron` and `LinearProgramming.IsPrimalFeasible`. -/
theorem mem_stdPolyhedron_iff_isPrimalFeasible {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ stdPolyhedron A b ↔ LinearProgramming.IsPrimalFeasible A b x.ofLp := Iff.rfl

private def coordLinearMap {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def matRowLinearMap {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ where
  toFun x := (A *ᵥ x.ofLp) i
  map_add' x y := by simp [Matrix.mulVec_add]
  map_smul' r x := by simp [Matrix.mulVec_smul]

private def affineOfLinearSubConst {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (c : ℝ) :
    EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ where
  toFun x := L x - c
  linear := L
  map_vadd' p v := by simp only [vadd_eq_add, map_add]; ring
  cont := L.continuous_of_finiteDimensional.sub continuous_const

/-- Every standard-form LP feasible set `stdPolyhedron A b` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_stdPolyhedron {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) : TauCeti.IsConvexPolyhedron (stdPolyhedron A b) := by
  let g : Fin m ⊕ Fin m ⊕ Fin d → (EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun i ↦ affineOfLinearSubConst (matRowLinearMap A i) (b i))
      (Sum.elim (fun i ↦ affineOfLinearSubConst (-(matRowLinearMap A i)) (-b i))
        (fun j ↦ affineOfLinearSubConst (-(coordLinearMap j)) 0))
  have hg1 (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
      g (Sum.inl i) x = (A *ᵥ x.ofLp) i - b i := rfl
  have hg2 (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
      g (Sum.inr (Sum.inl i)) x = b i - (A *ᵥ x.ofLp) i := by
    change -(A *ᵥ x.ofLp) i - -b i = _
    ring
  have hg3 (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      g (Sum.inr (Sum.inr j)) x = -x j := by
    change -x j - 0 = _
    ring
  have heq : stdPolyhedron A b = {x | ∀ k, g k x ≤ 0} := by
    ext x
    simp only [mem_stdPolyhedron_iff, mem_ofPred_eq, Sum.forall, hg1, hg2, hg3,
      sub_nonpos, neg_nonpos]
    constructor
    · rintro ⟨hmul, hnn⟩
      refine ⟨fun i ↦ by rw [hmul], fun i ↦ by rw [hmul], hnn⟩
    · rintro ⟨hle, hge, hnn⟩
      exact ⟨funext fun i ↦ le_antisymm (hle i) (hge i), hnn⟩
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- `stdPolyhedron A b` is closed. -/
theorem isClosed_stdPolyhedron {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    IsClosed (stdPolyhedron A b) := (isConvexPolyhedron_stdPolyhedron A b).isClosed

/-- `stdPolyhedron A b` is convex. -/
theorem convex_stdPolyhedron {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (stdPolyhedron A b) := (isConvexPolyhedron_stdPolyhedron A b).convex

/-- A bounded `stdPolyhedron A b` is compact. -/
theorem isCompact_stdPolyhedron {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    (hbdd : Bornology.IsBounded (stdPolyhedron A b)) : IsCompact (stdPolyhedron A b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_stdPolyhedron A b) hbdd

/-- A nonempty bounded `stdPolyhedron A b` is a `Convex.IsCompactPolyhedron`. -/
theorem isCompactPolyhedron_of_stdPolyhedron {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} (hne : (stdPolyhedron A b).Nonempty)
    (hbdd : Bornology.IsBounded (stdPolyhedron A b)) :
    Convex.IsCompactPolyhedron (stdPolyhedron A b) :=
  ⟨hne, isCompact_stdPolyhedron hbdd, isConvexPolyhedron_stdPolyhedron A b⟩

/-- A nonempty bounded `stdPolyhedron A b` is a `Convex.IsPolytope`. -/
theorem isPolytope_of_stdPolyhedron {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    (hne : (stdPolyhedron A b).Nonempty) (hbdd : Bornology.IsBounded (stdPolyhedron A b)) :
    Convex.IsPolytope (stdPolyhedron A b) :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_of_stdPolyhedron hne hbdd)).2

/-- Indices of coordinates that are nonzero at some point of `X`. -/
def activeIndices {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) : Set (Fin d) :=
  {i | ∃ x ∈ X, x i ≠ 0}

/-- Definitional unfolding of `activeIndices`. -/
theorem activeIndices_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    activeIndices X = {i | ∃ x ∈ X, x i ≠ 0} := rfl

/-- Membership characterization for `activeIndices`. -/
@[simp, grind =]
theorem mem_activeIndices_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {i : Fin d} :
    i ∈ activeIndices X ↔ ∃ x ∈ X, x i ≠ 0 := Iff.rfl

/-- Subspace spanned by the canonical basis vectors corresponding to `activeIndices X`. -/
noncomputable def activeCoordSpan {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ ((fun i ↦ EuclideanSpace.single i (1 : ℝ)) '' activeIndices X)

/-- Definitional unfolding of `activeCoordSpan`. -/
theorem activeCoordSpan_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    activeCoordSpan X =
      Submodule.span ℝ ((fun i ↦ EuclideanSpace.single i (1 : ℝ)) '' activeIndices X) := rfl

/-- Membership characterization for `activeCoordSpan`: a vector belongs to `activeCoordSpan X`
iff all coordinates outside `activeIndices X` vanish. -/
@[simp, grind =]
theorem mem_activeCoordSpan_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ activeCoordSpan X ↔ ∀ i, i ∉ activeIndices X → v i = 0 := by
  classical
  constructor
  · intro hv i hi
    rw [activeCoordSpan_def] at hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j, hj, rfl⟩ := h
      have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
      change (EuclideanSpace.single j (1 : ℝ)).ofLp i = 0
      exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hij 1
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hx]
  · intro hzero
    have hsum : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      change v.ofLp j = (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)).ofLp j
      rw [WithLp.ofLp_sum]
      simp [Finset.sum_apply, WithLp.ofLp_smul, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ activeIndices X
    · exact Submodule.smul_mem _ (v i) (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hzero i hi, zero_smul]
      exact Submodule.zero_mem _

/-- Kernel `{x | A *ᵥ x.ofLp = 0}` of a matrix `A` as a submodule of `EuclideanSpace ℝ (Fin d)`. -/
def matKerSubmodule {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | A *ᵥ x.ofLp = 0}
  add_mem' {x y} hx hy := by
    change A *ᵥ (x.ofLp + y.ofLp) = 0
    rw [Matrix.mulVec_add, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' r {x} hx := by
    change A *ᵥ (r • x.ofLp) = 0
    rw [Matrix.mulVec_smul, hx, smul_zero]

/-- Definitional unfolding of `matKerSubmodule`. -/
theorem matKerSubmodule_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    (matKerSubmodule A : Set (EuclideanSpace ℝ (Fin d))) = {x | A *ᵥ x.ofLp = 0} := rfl

/-- Membership characterization for `matKerSubmodule`. -/
@[simp, grind =]
theorem mem_matKerSubmodule_iff {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ matKerSubmodule A ↔ A *ᵥ x.ofLp = 0 := Iff.rfl

/-- Any difference of two points in `stdPolyhedron A b` lies in
`activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A`. -/
theorem sub_mem_activeCoordSpan_inf_matKerSubmodule {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ stdPolyhedron A b) (hy : y ∈ stdPolyhedron A b) :
    x - y ∈ activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A := by
  refine ⟨mem_activeCoordSpan_iff.mpr fun i hi ↦ ?_, mem_matKerSubmodule_iff.mpr ?_⟩
  · have hxi : x i = 0 := by
      by_contra hne
      exact hi ⟨x, hx, hne⟩
    have hyi : y i = 0 := by
      by_contra hne
      exact hi ⟨y, hy, hne⟩
    simp [hxi, hyi]
  · rw [WithLp.ofLp_sub, Matrix.mulVec_sub, hx.1, hy.1, sub_self]

/-- The direction subspace `vectorSpan ℝ (stdPolyhedron A b)` is contained in
`activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A`. -/
theorem vectorSpan_stdPolyhedron_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    vectorSpan ℝ (stdPolyhedron A b) ≤ activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact sub_mem_activeCoordSpan_inf_matKerSubmodule hx hy

end StandardPolyhedron

/-! ### 2. Optimal sets, dataset sufficiency, and projection characterization -/

section Sufficiency

variable {E : Type*}

section OptimalSetBasic

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Set of minimizers of `x ↦ ⟪c, x⟫_ℝ` over `X`. -/
def optimalSet (X : Set E) (c : E) : Set E := {x ∈ X | ∀ y ∈ X, ⟪c, x⟫_ℝ ≤ ⟪c, y⟫_ℝ}

/-- Definitional unfolding of `optimalSet`. -/
theorem optimalSet_def (X : Set E) (c : E) :
    optimalSet X c = {x ∈ X | ∀ y ∈ X, ⟪c, x⟫_ℝ ≤ ⟪c, y⟫_ℝ} := rfl

/-- Membership characterization for `optimalSet`. -/
@[simp, grind =]
theorem mem_optimalSet_iff {X : Set E} {c x : E} :
    x ∈ optimalSet X c ↔ x ∈ X ∧ ∀ y ∈ X, ⟪c, x⟫_ℝ ≤ ⟪c, y⟫_ℝ := Iff.rfl

/-- Minimizing `⟪c, ·⟫_ℝ` over `X` coincides with maximizing `⟪·, -c⟫_ℝ` over `X`. -/
theorem optimalSet_eq_supportFaceSet_neg (X : Set E) (c : E) :
    optimalSet X c = Convex.supportFaceSet X (-c) := by
  ext x
  simp only [mem_optimalSet_iff, Convex.mem_supportFaceSet_iff, inner_neg_right, neg_le_neg_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ by
    rw [real_inner_comm c x, real_inner_comm c y]

/-- Every optimal solution belongs to the feasible set `X`. -/
theorem optimalSet_subset (X : Set E) (c : E) : optimalSet X c ⊆ X := fun _ hx ↦ hx.1

/-- `optimalSet X c` is convex whenever `X` is convex. -/
theorem convex_optimalSet {X : Set E} (hX : Convex ℝ X) (c : E) : Convex ℝ (optimalSet X c) := by
  rw [optimalSet_eq_supportFaceSet_neg]; exact Convex.convex_supportFaceSet hX (-c)

/-- `optimalSet X c` is an exposed face of `X`. -/
theorem optimalSet_isFace (X : Set E) (c : E) : Convex.IsFace X (optimalSet X c) := by
  rw [optimalSet_eq_supportFaceSet_neg]; exact Convex.isFace_supportFaceSet X (-c)

/-- Extreme points of `optimalSet X c` are the extreme points of `X` lying in `optimalSet X c`. -/
theorem extremePoints_optimalSet_eq (X : Set E) (c : E) :
    (optimalSet X c).extremePoints ℝ = X.extremePoints ℝ ∩ optimalSet X c :=
  (optimalSet_isFace X c).extremePoints_eq

/-- Every face `optimalSet X c` of a convex polytope `X` is again a convex polytope. -/
theorem optimalSet_isPolytope {X : Set E} (hX : Convex.IsPolytope X) (c : E) :
    Convex.IsPolytope (optimalSet X c) :=
  hX.of_isFace (optimalSet_isFace X c)

end OptimalSetBasic

section OptimalSetNormed

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `optimalSet X c` is nonempty when `X` is nonempty and compact. -/
theorem optimalSet_nonempty {X : Set E} (hX : IsCompact X) (hXne : X.Nonempty) (c : E) :
    (optimalSet X c).Nonempty := by
  rw [optimalSet_eq_supportFaceSet_neg]; exact Convex.supportFaceSet_nonempty hX hXne (-c)

/-- `optimalSet X c` is compact when `X` is compact. -/
theorem isCompact_optimalSet {X : Set E} (hX : IsCompact X) (c : E) :
    IsCompact (optimalSet X c) := by
  rw [optimalSet_eq_supportFaceSet_neg]; exact Convex.isCompact_supportFaceSet hX (-c)

/-- For a convex polytope `X`, `optimalSet X c` is the convex hull of the extreme points of `X`
lying in it. -/
theorem optimalSet_eq_convexHull_extremePoints {X : Set E} (hX : Convex.IsPolytope X) (c : E) :
    optimalSet X c = convexHull ℝ (X.extremePoints ℝ ∩ optimalSet X c) :=
  (optimalSet_isFace X c).eq_convexHull_extremePoints hX

end OptimalSetNormed

section SufficiencyDefs

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite tuple of queries `q : Fin N → E` is sufficient for `(X, C)` if there exists a mapping
recovering `optimalSet X c` solely from the observed inner products `fun i ↦ ⟪c, q i⟫_ℝ` for all
`c ∈ C`. -/
def IsSufficientTuple (X C : Set E) {N : ℕ} (q : Fin N → E) : Prop :=
  ∃ Xhat : (Fin N → ℝ) → Set E,
    (∀ y, Xhat y ⊆ X) ∧ ∀ c ∈ C, Xhat (fun i ↦ ⟪c, q i⟫_ℝ) = optimalSet X c

/-- Definitional unfolding of `IsSufficientTuple`. -/
theorem isSufficientTuple_def (X C : Set E) {N : ℕ} (q : Fin N → E) :
    IsSufficientTuple X C q =
      (∃ Xhat : (Fin N → ℝ) → Set E,
        (∀ y, Xhat y ⊆ X) ∧ ∀ c ∈ C, Xhat (fun i ↦ ⟪c, q i⟫_ℝ) = optimalSet X c) := rfl

/-- Characterization of `IsSufficientTuple`. -/
@[simp, grind =]
theorem isSufficientTuple_iff {X C : Set E} {N : ℕ} {q : Fin N → E} :
    IsSufficientTuple X C q ↔
      ∃ Xhat : (Fin N → ℝ) → Set E,
        (∀ y, Xhat y ⊆ X) ∧ ∀ c ∈ C, Xhat (fun i ↦ ⟪c, q i⟫_ℝ) = optimalSet X c := Iff.rfl

/-- A dataset `D : Set E` is sufficient for `(X, C)` if there exists a mapping recovering
`optimalSet X c` solely from the observed inner products `fun q ↦ ⟪c, q.1⟫_ℝ` for all `c ∈ C`. -/
def IsSufficientDataset (X C D : Set E) : Prop :=
  ∃ Xhat : (D → ℝ) → Set E,
    (∀ y, Xhat y ⊆ X) ∧ ∀ c ∈ C, Xhat (fun q ↦ ⟪c, q.1⟫_ℝ) = optimalSet X c

/-- Definitional unfolding of `IsSufficientDataset`. -/
theorem isSufficientDataset_def (X C D : Set E) :
    IsSufficientDataset X C D =
      (∃ Xhat : (D → ℝ) → Set E,
        (∀ y, Xhat y ⊆ X) ∧ ∀ c ∈ C, Xhat (fun q ↦ ⟪c, q.1⟫_ℝ) = optimalSet X c) := rfl

/-- Characterization of `IsSufficientDataset`. -/
@[simp, grind =]
theorem isSufficientDataset_iff {X C D : Set E} :
    IsSufficientDataset X C D ↔
      ∃ Xhat : (D → ℝ) → Set E,
        (∀ y, Xhat y ⊆ X) ∧ ∀ c ∈ C, Xhat (fun q ↦ ⟪c, q.1⟫_ℝ) = optimalSet X c := Iff.rfl

/-- Sufficiency of a finite query tuple `q` is equivalent to sufficiency of its range `Set.range q`.
-/
theorem isSufficientTuple_iff_isSufficientDataset_range {X C : Set E} {N : ℕ} (q : Fin N → E) :
    IsSufficientTuple X C q ↔ IsSufficientDataset X C (Set.range q) := by
  classical
  constructor
  · rintro ⟨Xhat, hsub, hrec⟩
    refine ⟨fun f ↦ Xhat (fun i ↦ f ⟨q i, Set.mem_range_self i⟩), fun _ ↦ hsub _, fun c hc ↦ ?_⟩
    simpa using hrec c hc
  · rintro ⟨Xhat, hsub, hrec⟩
    refine ⟨fun y ↦ Xhat (fun z ↦ y (Classical.choose z.2)), fun _ ↦ hsub _, fun c hc ↦ ?_⟩
    convert hrec c hc using 2
    ext z
    exact congrArg (fun u ↦ ⟪c, u⟫_ℝ) (Classical.choose_spec z.2)

end SufficiencyDefs

section ProjectionCharacterization

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two vectors have the same orthogonal projection onto `Submodule.span ℝ D` iff they have the same
inner products with every element of `D`. -/
theorem starProjection_span_eq_iff (D : Set E) (c c' : E) :
    (Submodule.span ℝ D).starProjection c = (Submodule.span ℝ D).starProjection c' ↔
      ∀ q ∈ D, ⟪c, q⟫_ℝ = ⟪c', q⟫_ℝ := by
  let F : Submodule ℝ E := Submodule.span ℝ D
  constructor
  · intro heq q hq
    have hqF : q ∈ F := Submodule.subset_span hq
    have hc := Submodule.starProjection_inner_eq_zero (K := F) c q hqF
    have hc' := Submodule.starProjection_inner_eq_zero (K := F) c' q hqF
    rw [inner_sub_left, sub_eq_zero] at hc hc'
    rw [hc, hc', heq]
  · intro hinner
    have horth : c - c' ∈ Fᗮ := by
      rw [Submodule.mem_orthogonal']
      intro w hw
      refine Submodule.span_induction (p := fun w _ ↦ ⟪c - c', w⟫_ℝ = 0) ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hw
      intro q hq
      rw [inner_sub_left, hinner q hq, sub_self]
    have hproj : F.starProjection (c - c') = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem F) (by simpa using horth)
    rw [map_sub, sub_eq_zero] at hproj
    exact hproj

/-- A dataset `D` is sufficient for `(X, C)` iff any two cost vectors in `C` with the same
orthogonal projection onto `Submodule.span ℝ D` have the same optimal solution set in `X`. -/
theorem isSufficientDataset_iff_proj {X C D : Set E} :
    IsSufficientDataset X C D ↔
      ∀ c ∈ C, ∀ c' ∈ C,
        (Submodule.span ℝ D).starProjection c = (Submodule.span ℝ D).starProjection c' →
          optimalSet X c = optimalSet X c' := by
  classical
  constructor
  · rintro ⟨Xhat, _, hrec⟩ c hc c' hc' hproj
    have hfun : (fun q : D ↦ ⟪c, q.1⟫_ℝ) = fun q : D ↦ ⟪c', q.1⟫_ℝ :=
      funext fun q ↦ (starProjection_span_eq_iff D c c').mp hproj q.1 q.2
    rw [← hrec c hc, ← hrec c' hc', hfun]
  · intro hproj
    let Xhat : (D → ℝ) → Set E := fun y ↦
      if h : ∃ c ∈ C, (fun q : D ↦ ⟪c, q.1⟫_ℝ) = y then optimalSet X h.choose else ∅
    refine ⟨Xhat, fun y ↦ ?_, fun c hc ↦ ?_⟩
    · dsimp [Xhat]
      split_ifs
      · exact optimalSet_subset _ _
      · exact Set.empty_subset _
    · have hex : ∃ c' ∈ C, (fun q : D ↦ ⟪c', q.1⟫_ℝ) = fun q : D ↦ ⟪c, q.1⟫_ℝ := ⟨c, hc, rfl⟩
      dsimp [Xhat]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      refine hproj hex.choose hex.choose_spec.1 c hc ?_
      refine (starProjection_span_eq_iff D hex.choose c).mpr fun q hq ↦ ?_
      exact congrFun hex.choose_spec.2 ⟨q, hq⟩

/-- A finite query tuple `q` is sufficient for `(X, C)` iff any two cost vectors in `C` with the
same orthogonal projection onto `Submodule.span ℝ (Set.range q)` have the same optimal solution set
in `X`. -/
theorem isSufficientTuple_iff_proj {X C : Set E} {N : ℕ} (q : Fin N → E) :
    IsSufficientTuple X C q ↔
      ∀ c ∈ C, ∀ c' ∈ C,
        (Submodule.span ℝ (Set.range q)).starProjection c =
          (Submodule.span ℝ (Set.range q)).starProjection c' →
          optimalSet X c = optimalSet X c' :=
  (isSufficientTuple_iff_isSufficientDataset_range q).trans isSufficientDataset_iff_proj

end ProjectionCharacterization

end Sufficiency

/-! ### 3. Relative interior, relatively open sets, and affine hulls -/

section RelativeOpenness

/-- A set `C` is **relatively open** if it is contained in its intrinsic interior. -/
def IsRelativelyOpen {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (C : Set E) : Prop :=
  C ⊆ intrinsicInterior ℝ C

/-- Definitional unfolding of `IsRelativelyOpen`. -/
theorem isRelativelyOpen_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (C : Set E) : IsRelativelyOpen C = (C ⊆ intrinsicInterior ℝ C) := rfl

/-- Membership characterization for `IsRelativelyOpen`. -/
@[simp, grind =]
theorem isRelativelyOpen_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {C : Set E} : IsRelativelyOpen C ↔ C ⊆ intrinsicInterior ℝ C := Iff.rfl

/-- `C` is relatively open iff `C = intrinsicInterior ℝ C`. -/
theorem isRelativelyOpen_iff_eq_intrinsicInterior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {C : Set E} :
    IsRelativelyOpen C ↔ C = intrinsicInterior ℝ C :=
  ⟨fun h ↦ Subset.antisymm h intrinsicInterior_subset, fun h ↦ h.subset⟩

/-- Ball characterization of relative openness: `C` is relatively open iff every `x ∈ C` admits
`ε > 0` such that `Metric.ball x ε ∩ affineSpan ℝ C ⊆ C`. -/
theorem isRelativelyOpen_iff_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} :
    IsRelativelyOpen C ↔
      ∀ x ∈ C, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ∩ (affineSpan ℝ C : Set E) ⊆ C := by
  constructor
  · intro hC x hx
    obtain ⟨_, hev⟩ := (TauCeti.mem_intrinsicInterior_iff_eventually).mp (hC hx)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    exact ⟨ε, hε, fun y ⟨hyb, hyaff⟩ ↦ hball y hyb hyaff⟩
  · intro h x hx
    refine (TauCeti.mem_intrinsicInterior_iff_eventually).mpr ⟨subset_affineSpan ℝ C hx, ?_⟩
    obtain ⟨ε, hε, hball⟩ := h x hx
    exact Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun y hyb hyaff ↦ hball ⟨hyb, hyaff⟩⟩

/-- Every open set is relatively open. -/
theorem isRelativelyOpen_of_isOpen {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {C : Set E} (hC : IsOpen C) : IsRelativelyOpen C := by
  intro x hx
  exact interior_subset_intrinsicInterior (𝕜 := ℝ) (hC.interior_eq.symm ▸ hx)

/-- Any singleton is relatively open. -/
theorem isRelativelyOpen_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (x : E) : IsRelativelyOpen ({x} : Set E) := by
  simp [isRelativelyOpen_iff]

/-- Basepoint translation formula for `vectorSpan ℝ`: for `c₀ ∈ C`,
`vectorSpan ℝ C = Submodule.span ℝ ((· - c₀) '' C)`. -/
theorem vectorSpan_eq_span_vsub_base {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    {c₀ : E} (hc₀ : c₀ ∈ C) :
    vectorSpan ℝ C = Submodule.span ℝ ((· - c₀) '' C) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change x -ᵥ y ∈ Submodule.span ℝ ((· - c₀) '' C)
    rw [vsub_eq_sub, show x - y = (x - c₀) - (y - c₀) by abel]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      (Submodule.subset_span ⟨y, hy, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    exact vsub_mem_vectorSpan ℝ hx hc₀

/-- For `c₀ ∈ C`, `(affineSpan ℝ C : Set E) = c₀ +ᵥ (vectorSpan ℝ C : Set E)`. -/
theorem affineSpan_eq_vadd_vectorSpan {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    {c₀ : E} (hc₀ : c₀ ∈ C) :
    (affineSpan ℝ C : Set E) = c₀ +ᵥ (vectorSpan ℝ C : Set E) := by
  ext y
  rw [Set.mem_vadd_set, ← direction_affineSpan]
  constructor
  · intro hy
    exact ⟨y - c₀, AffineSubspace.vsub_mem_direction hy (subset_affineSpan ℝ C hc₀),
      by simp [vadd_eq_add]⟩
  · rintro ⟨v, hv, rfl⟩
    rw [vadd_eq_add, add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ C hc₀)

end RelativeOpenness

/-! ### 4. Feasible directions, extreme directions, optimality cones, and reachable solutions -/

section FeasibleAndExtremalDirs

variable {E : Type*}

section BasicFeasibleDirs

variable [AddCommGroup E] [Module ℝ E]

/-- Set of feasible directions from `x` in `X`: `{δ | ∃ ε : ℝ, 0 < ε ∧ x + ε • δ ∈ X}`. -/
public abbrev feasibleDirs (X : Set E) (x : E) : Set E :=
  VariationalAnalysis.feasibleDirCone X x

/-- Definitional unfolding of `feasibleDirs`. -/
theorem feasibleDirs_def (X : Set E) (x : E) :
    feasibleDirs X x = {δ | ∃ ε : ℝ, 0 < ε ∧ x + ε • δ ∈ X} := rfl

/-- Membership characterization for `feasibleDirs`. -/
theorem mem_feasibleDirs_iff {X : Set E} {x δ : E} :
    δ ∈ feasibleDirs X x ↔ ∃ ε : ℝ, 0 < ε ∧ x + ε • δ ∈ X := Iff.rfl

/-- `0` is a feasible direction at any point of `X`. -/
theorem zero_mem_feasibleDirs {X : Set E} {x : E} (hx : x ∈ X) :
    (0 : E) ∈ feasibleDirs X x :=
  VariationalAnalysis.zero_mem_feasibleDirCone_iff.mpr hx

/-- `feasibleDirs X x` is closed under nonnegative scaling whenever `x ∈ X`. -/
theorem smul_mem_feasibleDirs {X : Set E} {x δ : E} (hx : x ∈ X) {r : ℝ} (hr : 0 ≤ r)
    (hδ : δ ∈ feasibleDirs X x) : r • δ ∈ feasibleDirs X x :=
  VariationalAnalysis.smul_mem_feasibleDirCone_of_nonneg hx hr hδ

/-- `feasibleDirs X x` is closed under addition whenever `X` is convex. -/
theorem add_mem_feasibleDirs {X : Set E} (hX : Convex ℝ X) {x δ₁ δ₂ : E}
    (h₁ : δ₁ ∈ feasibleDirs X x) (h₂ : δ₂ ∈ feasibleDirs X x) :
    δ₁ + δ₂ ∈ feasibleDirs X x := by
  obtain ⟨ε₁, hε₁, hm₁⟩ := h₁
  obtain ⟨ε₂, hε₂, hm₂⟩ := h₂
  have hsum_pos : 0 < ε₁ + ε₂ := add_pos hε₁ hε₂
  refine ⟨ε₁ * ε₂ / (ε₁ + ε₂), div_pos (mul_pos hε₁ hε₂) hsum_pos, ?_⟩
  have hcomb : x + (ε₁ * ε₂ / (ε₁ + ε₂)) • (δ₁ + δ₂) =
      (ε₂ / (ε₁ + ε₂)) • (x + ε₁ • δ₁) + (ε₁ / (ε₁ + ε₂)) • (x + ε₂ • δ₂) := by
    simp only [smul_add, smul_smul]
    have h1 : ε₂ / (ε₁ + ε₂) * ε₁ = ε₁ * ε₂ / (ε₁ + ε₂) := by ring
    have h2 : ε₁ / (ε₁ + ε₂) * ε₂ = ε₁ * ε₂ / (ε₁ + ε₂) := by ring
    rw [h1, h2, add_add_add_comm, ← add_smul, ← add_div, add_comm ε₂ ε₁, div_self hsum_pos.ne',
      one_smul]
  rw [hcomb]
  exact hX hm₁ hm₂ (div_nonneg hε₂.le hsum_pos.le) (div_nonneg hε₁.le hsum_pos.le)
    (by rw [← add_div, add_comm ε₂ ε₁, div_self hsum_pos.ne'])

/-- Differences from `x` to points of `X` are feasible directions at `x`. -/
theorem sub_mem_feasibleDirs {X : Set E} {x y : E} (hy : y ∈ X) :
    y - x ∈ feasibleDirs X x :=
  VariationalAnalysis.sub_mem_feasibleDirCone hy

/-- Pointed cone of feasible directions of a convex set `X` at `x ∈ X`. -/
def feasibleCone {X : Set E} (hX : Convex ℝ X) {x : E} (hx : x ∈ X) :
    PointedCone ℝ E where
  carrier := feasibleDirs X x
  add_mem' := add_mem_feasibleDirs hX
  zero_mem' := zero_mem_feasibleDirs hx
  smul_mem' r _ h := smul_mem_feasibleDirs hx r.2 h

/-- Membership characterization for `feasibleCone`. -/
@[simp, grind =]
theorem mem_feasibleCone_iff {X : Set E} (hX : Convex ℝ X) {x : E} (hx : x ∈ X) {δ : E} :
    δ ∈ feasibleCone hX hx ↔ ∃ ε : ℝ, 0 < ε ∧ x + ε • δ ∈ X := Iff.rfl

end BasicFeasibleDirs

section StdPolyhedronFeasibleDirs

/-- Explicit linear-inequality characterization of `feasibleDirs (stdPolyhedron A b) x`:
`δ` is a feasible direction at `x ∈ stdPolyhedron A b` iff `A *ᵥ δ.ofLp = 0` and `0 ≤ δ i`
whenever `x i = 0`. -/
theorem feasibleDirs_stdPolyhedron_iff {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ stdPolyhedron A b) {δ : EuclideanSpace ℝ (Fin d)} :
    δ ∈ feasibleDirs (stdPolyhedron A b) x ↔ A *ᵥ δ.ofLp = 0 ∧ ∀ i, x i = 0 → 0 ≤ δ i := by
  classical
  constructor
  · rintro ⟨ε, hε, hmem⟩
    rw [mem_stdPolyhedron_iff] at hmem
    have hmul : A *ᵥ δ.ofLp = 0 := by
      have h1 : A *ᵥ (x + ε • δ).ofLp = A *ᵥ x.ofLp + ε • (A *ᵥ δ.ofLp) := by
        simp [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [hx.1, hmem.1] at h1
      have h2 : ε • (A *ᵥ δ.ofLp) = 0 := by
        have := congrArg (· - b) h1.symm
        simpa using this
      exact (smul_eq_zero.mp h2).resolve_left hε.ne'
    refine ⟨hmul, fun i hxi ↦ ?_⟩
    have hnn := hmem.2 i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hxi, zero_add] at hnn
    exact nonneg_of_mul_nonneg_right hnn hε
  · rintro ⟨hmul, hnn⟩
    let J : Finset (Fin d) := Finset.univ.filter (fun i ↦ δ i < 0)
    let M : ℝ := 1 + ∑ i ∈ J, (-δ i) / x i
    have hterm_nn : ∀ i ∈ J, 0 ≤ (-δ i) / x i := fun i hi ↦
      div_nonneg (neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le) (hx.2 i)
    have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
    refine ⟨M⁻¹, inv_pos.mpr hM_pos, mem_stdPolyhedron_iff.mpr ⟨?_, fun i ↦ ?_⟩⟩
    · simp [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hx.1, hmul]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hi : δ i < 0
      · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hxi_pos : 0 < x i := lt_of_le_of_ne (hx.2 i) fun h0 ↦
          not_le_of_gt hi (hnn i h0.symm)
        have hleM : (-δ i) / x i ≤ M :=
          (Finset.single_le_sum hterm_nn hiJ).trans (by dsimp [M]; linarith)
        have hmul_le : M⁻¹ * (-δ i) ≤ x i := by
          rw [inv_mul_le_iff₀ hM_pos]
          exact (div_le_iff₀ hxi_pos).mp hleM
        linarith
      · have hδ_nn : 0 ≤ δ i := not_lt.mp hi
        exact add_nonneg (hx.2 i) (mul_nonneg (inv_nonneg.mpr hM_pos.le) hδ_nn)

/-- Every feasible direction at `x ∈ stdPolyhedron A b` belongs to
`activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A`. -/
theorem feasibleDirs_subset_active_inter_ker {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ stdPolyhedron A b) :
    feasibleDirs (stdPolyhedron A b) x ⊆
      (activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A : Set _) := by
  rintro δ ⟨ε, hε, hmem⟩
  have hsub : (x + ε • δ) - x ∈ activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A :=
    sub_mem_activeCoordSpan_inf_matKerSubmodule hmem hx
  rw [add_sub_cancel_left] at hsub
  simpa [inv_smul_smul₀ hε.ne'] using
    (activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A).smul_mem ε⁻¹ hsub

end StdPolyhedronFeasibleDirs

section ExtremalDirs

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Set of **extreme directions** from an extreme point `xStar` in `X`: vectors `x' - xStar`
pointing along edges `segment ℝ xStar x'` to neighboring extreme points `x' ≠ xStar`. -/
def extremalDirs (X : Set E) (xStar : E) : Set E :=
  {δ | ∃ x' ∈ X.extremePoints ℝ, x' ≠ xStar ∧ Convex.IsEdge X (segment ℝ xStar x') ∧
    δ = x' - xStar}

/-- Definitional unfolding of `extremalDirs`. -/
theorem extremalDirs_def (X : Set E) (xStar : E) :
    extremalDirs X xStar =
      {δ | ∃ x' ∈ X.extremePoints ℝ, x' ≠ xStar ∧ Convex.IsEdge X (segment ℝ xStar x') ∧
        δ = x' - xStar} := rfl

/-- Membership characterization for `extremalDirs`. -/
@[simp, grind =]
theorem mem_extremalDirs_iff {X : Set E} {xStar δ : E} :
    δ ∈ extremalDirs X xStar ↔
      ∃ x' ∈ X.extremePoints ℝ, x' ≠ xStar ∧ Convex.IsEdge X (segment ℝ xStar x') ∧
        δ = x' - xStar := Iff.rfl

/-- Every convex polytope has finitely many extreme directions at any point. -/
theorem extremalDirs_finite {X : Set E} (hX : Convex.IsPolytope X) (xStar : E) :
    (extremalDirs X xStar).Finite := by
  refine (hX.extremePoints_finite.image (· - xStar)).subset ?_
  rintro _ ⟨x', hx', _, _, rfl⟩
  exact ⟨x', hx', rfl⟩

/-- Every extreme direction at `xStar ∈ X` is a feasible direction at `xStar`. -/
theorem extremalDirs_subset_feasibleDirs (X : Set E) (xStar : E) :
    extremalDirs X xStar ⊆ feasibleDirs X xStar := by
  rintro _ ⟨x', hx', _, _, rfl⟩
  exact sub_mem_feasibleDirs (extremePoints_subset hx')

/-- Adding an extreme direction `δ ∈ extremalDirs X xStar` to `xStar` yields an extreme point of
`X`. -/
theorem point_add_mem_extremePoints_of_mem_extremalDirs {X : Set E} {xStar δ : E}
    (hδ : δ ∈ extremalDirs X xStar) : xStar + δ ∈ X.extremePoints ℝ := by
  obtain ⟨x', hx', _, _, rfl⟩ := hδ
  simpa using hx'

end ExtremalDirs

section PolytopeFeasibleConicHull

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma mem_add_smul_of_le {X : Set E} (hX : Convex ℝ X) {x d : E} (hx : x ∈ X)
    {ε s : ℝ} (hε : 0 < ε) (hm : x + ε • d ∈ X) (hs : 0 ≤ s) (hsε : s ≤ ε) :
    x + s • d ∈ X := by
  have hcomb : x + s • d = (1 - s / ε) • x + (s / ε) • (x + ε • d) := by
    simp only [smul_add, smul_smul]
    rw [div_mul_cancel₀ _ hε.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  rw [hcomb]
  exact hX hx hm (sub_nonneg.mpr ((div_le_one hε).mpr hsε))
    (div_nonneg hs hε.le) (sub_add_cancel _ _)

/-- The feasible directions cone of a convex polytope `X` at any point `xStar ∈ X` is finitely
generated. -/
theorem feasibleCone_fg {X : Set E} (hX : Convex.IsPolytope X) {xStar : E}
    (hxStar : xStar ∈ X) : (feasibleCone hX.convex hxStar).FG := by
  classical
  have hcp : Convex.IsCompactPolyhedron X :=
    Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨⟨xStar, hxStar⟩, hX⟩
  obtain ⟨-, -, r, l, c, hXeq⟩ := Convex.isCompactPolyhedron_iff_exists_halfspace.mp hcp
  let I : Finset (Fin r) := Finset.univ.filter (fun j ↦ l j xStar = c j)
  let F : Finset (Module.Dual ℝ E) := I.image (fun j ↦ -(l j).toLinearMap)
  have hdual : feasibleCone hX.convex hxStar = PointedCone.dual LinearMap.id (F : Set _) := by
    ext δ
    simp only [mem_feasibleCone_iff, PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, F,
      Finset.mem_image, I, Finset.mem_filter, Finset.mem_univ, true_and, forall_exists_index,
      and_imp]
    constructor
    · rintro ⟨ε, hε, hmem⟩ _ j hj rfl
      rw [hXeq, mem_iInter] at hmem
      have hle := hmem j
      simp only [ContinuousLinearMap.mem_supportingHalfspace_iff, map_add, map_smul,
        smul_eq_mul, hj] at hle
      have hmul : ε * l j δ ≤ 0 := by linarith
      have hlδ : l j δ ≤ 0 := nonpos_of_mul_nonpos_right hmul hε
      simp [hlδ]
    · intro hle
      let J : Finset (Fin r) := Finset.univ.filter (fun j ↦ 0 < l j δ)
      let M : ℝ := 1 + ∑ j ∈ J, l j δ / (c j - l j xStar)
      have hterm_nn : ∀ j ∈ J, 0 ≤ l j δ / (c j - l j xStar) := fun j hj ↦ by
        have hx_le : l j xStar ≤ c j := by
          have := hxStar; rw [hXeq, mem_iInter] at this; exact this j
        have hlt : l j xStar < c j := lt_of_le_of_ne hx_le fun heq ↦ by
          have := hle j heq rfl
          simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, Left.nonneg_neg_iff]
            at this
          exact not_le_of_gt (Finset.mem_filter.mp hj).2 this
        exact div_nonneg (Finset.mem_filter.mp hj).2.le (sub_pos.mpr hlt).le
      have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
      refine ⟨M⁻¹, inv_pos.mpr hM_pos, ?_⟩
      rw [hXeq, mem_iInter]; intro j
      simp only [ContinuousLinearMap.mem_supportingHalfspace_iff, map_add, map_smul, smul_eq_mul]
      have hx_le : l j xStar ≤ c j := by
        have := hxStar; rw [hXeq, mem_iInter] at this; exact this j
      by_cases hj : 0 < l j δ
      · have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hlt : l j xStar < c j := lt_of_le_of_ne hx_le fun heq ↦ by
          have := hle j heq rfl
          simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, Left.nonneg_neg_iff]
            at this
          exact not_le_of_gt hj this
        have hleM : l j δ / (c j - l j xStar) ≤ M :=
          (Finset.single_le_sum hterm_nn hjJ).trans (by dsimp [M]; linarith)
        have hmul_le : M⁻¹ * l j δ ≤ c j - l j xStar := by
          rw [inv_mul_le_iff₀ hM_pos]
          exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hleM
        linarith
      · have hδ_le : l j δ ≤ 0 := not_lt.mp hj
        linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hM_pos.le) hδ_le]
  rw [hdual]
  exact (PointedCone.DualFG.dual_of_finset LinearMap.id F).fg

omit [FiniteDimensional ℝ E] in
/-- The feasible directions cone of a convex polytope `X` at an extreme point
`xStar ∈ X.extremePoints ℝ` is salient. -/
theorem feasibleCone_salient {X : Set E} (hX : Convex.IsPolytope X) {xStar : E}
    (hxStar : xStar ∈ X.extremePoints ℝ) :
    ((feasibleCone hX.convex (extremePoints_subset hxStar) : PointedCone ℝ E) :
      ConvexCone ℝ E).Salient := by
  rintro δ ⟨ε₁, hε₁, hm₁⟩ hδ0 ⟨ε₂, hε₂, hm₂⟩
  apply hδ0
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hp1 := mem_add_smul_of_le hX.convex (extremePoints_subset hxStar) hε₁ hm₁ hε.le
    (min_le_left ε₁ ε₂)
  have hp2 := mem_add_smul_of_le hX.convex (extremePoints_subset hxStar) hε₂ hm₂ hε.le
    (min_le_right ε₁ ε₂)
  have hmid : xStar ∈ openSegment ℝ (xStar + ε • δ) (xStar + ε • (-δ)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp only [smul_neg]; module⟩
  have heq : xStar + ε • δ = xStar := hxStar.2 hp1 hp2 hmid
  have hsmul : ε • δ = 0 := by simpa using heq
  exact (smul_eq_zero.mp hsmul).resolve_left hε.ne'

private lemma exists_pos_smul_mem_extremalDirs_of_isExtremalRayGen {X : Set E}
    (hX : Convex.IsPolytope X) {xStar : E} (hxStar : xStar ∈ X.extremePoints ℝ) {v : E}
    (hv : (feasibleCone hX.convex (extremePoints_subset hxStar)).IsExtremalRayGen v) :
    ∃ t : ℝ, 0 < t ∧ t • v ∈ extremalDirs X xStar := by
  let K := feasibleCone hX.convex (extremePoints_subset hxStar)
  have hv_ne : v ≠ 0 := hv.ne_zero
  obtain ⟨ε, hε, hmem⟩ := hv.mem
  let f : ℝ → E := fun t ↦ xStar + t • v
  have hf_closed : Topology.IsClosedEmbedding f := by
    have h1 : f = (fun y ↦ xStar + y) ∘ (fun t : ℝ ↦ t • v) := rfl
    rw [h1]
    exact (Homeomorph.addLeft xStar).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv_ne)
  let S : Set ℝ := Set.Ici (0 : ℝ) ∩ f ⁻¹' X
  have hS_cpt : IsCompact S := (hf_closed.isCompact_preimage hX.isCompact).inter_left isClosed_Ici
  have hεS : ε ∈ S := ⟨hε.le, hmem⟩
  obtain ⟨t₀, ht₀S, ht₀_max⟩ := hS_cpt.exists_isGreatest ⟨ε, hεS⟩
  have ht₀_pos : 0 < t₀ := hε.trans_le (ht₀_max hεS)
  let x' : E := f t₀
  have hx'X : x' ∈ X := ht₀S.2
  have hx'ne : x' ≠ xStar := fun heq ↦ by
    have h0 : t₀ • v = 0 := by simpa [x', f] using heq
    exact hv_ne ((smul_eq_zero.mp h0).resolve_left ht₀_pos.ne')
  have hray_mem : ∀ {y : E}, y ∈ X → y - xStar ∈ ℝ ∙₊ v → ∃ r : ℝ, 0 ≤ r ∧ r ≤ t₀ ∧ y = f r := by
    intro y hyX hyray
    obtain ⟨r, hr, hry⟩ := PointedCone.mem_hull_singleton.mp hyray
    have hyf : y = f r := by
      change r • v = y - xStar at hry
      dsimp [f]; rw [hry, add_sub_cancel]
    exact ⟨r, hr, ht₀_max ⟨hr, show f r ∈ X by rw [← hyf]; exact hyX⟩, hyf⟩
  have hx'_ext : x' ∈ X.extremePoints ℝ := by
    refine ⟨hx'X, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hsum : a • (y₁ - xStar) + b • (y₂ - xStar) = t₀ • v := by
      calc a • (y₁ - xStar) + b • (y₂ - xStar)
          = (a • y₁ + b • y₂) - (a + b) • xStar := by simp only [smul_sub, add_smul]; abel
        _ = t₀ • v := by rw [hmix, hab, one_smul]; simp [x', f]
    have hray_sum : a • (y₁ - xStar) + b • (y₂ - xStar) ∈ ℝ ∙₊ v := by
      rw [hsum]; exact PointedCone.smul_mem _ ht₀_pos.le (PointedCone.subset_hull rfl)
    have h1 := hv.isFaceOf.mem_of_smul_add_mem (sub_mem_feasibleDirs hy₁)
      (K.smul_mem hb.le (sub_mem_feasibleDirs hy₂)) ha hray_sum
    have h2 := hv.isFaceOf.mem_of_smul_add_mem (sub_mem_feasibleDirs hy₂)
      (K.smul_mem ha.le (sub_mem_feasibleDirs hy₁)) hb (by rwa [add_comm] at hray_sum)
    obtain ⟨r₁, hr₁_nn, hr₁_le, hy₁_eq⟩ := hray_mem hy₁ h1
    obtain ⟨r₂, hr₂_nn, hr₂_le, hy₂_eq⟩ := hray_mem hy₂ h2
    have hrt : a * r₁ + b * r₂ = t₀ := by
      have h0 : (a * r₁ + b * r₂ - t₀) • v = 0 := by
        have h1 : a • (r₁ • v) + b • (r₂ • v) = t₀ • v := by
          simpa [hy₁_eq, hy₂_eq, f] using hsum
        rw [sub_smul, add_smul, ← smul_smul, ← smul_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv_ne)
    have hr₁_eq : r₁ = t₀ := by nlinarith
    have hr₂_eq : r₂ = t₀ := by nlinarith
    rw [hy₁_eq, hr₁_eq]
  have hedge : Convex.IsEdge X (segment ℝ xStar x') := by
    refine ⟨(hX.isFace_iff_isExtreme (convex_segment xStar x')).mpr ⟨?_, ?_⟩,
      ⟨xStar, left_mem_segment ℝ xStar x'⟩, ?_⟩
    · exact hX.convex.segment_subset (extremePoints_subset hxStar) hx'X
    · intro y₁ hy₁ y₂ hy₂ z hz ⟨a, b, ha, hb, hab, hmix⟩
      obtain ⟨c, d, hc, hd, hcd, hzc⟩ := hz
      rcases eq_or_lt_of_le hd with rfl | hd_pos
      · have hzx : z = xStar := by simpa [show c = 1 by linarith] using hzc.symm
        have heq1 : y₁ = xStar := hxStar.2 hy₁ hy₂ ⟨a, b, ha, hb, hab, hmix.trans hzx⟩
        rw [heq1]
        exact left_mem_segment ℝ xStar x'
      · have hsum : a • (y₁ - xStar) + b • (y₂ - xStar) = (d * t₀) • v := by
          calc a • (y₁ - xStar) + b • (y₂ - xStar)
              = (a • y₁ + b • y₂) - (a + b) • xStar := by simp only [smul_sub, add_smul]; abel
            _ = (c • xStar + d • (xStar + t₀ • v)) - xStar := by
                  rw [hmix, hab, one_smul, ← hzc]
            _ = (d * t₀) • v := by
                  rw [smul_add, ← add_assoc, ← add_smul, hcd, one_smul, add_sub_cancel_left,
                    smul_smul]
        have hray_sum : a • (y₁ - xStar) + b • (y₂ - xStar) ∈ ℝ ∙₊ v := by
          rw [hsum]
          exact PointedCone.smul_mem _ (mul_nonneg hd_pos.le ht₀_pos.le)
            (PointedCone.subset_hull rfl)
        have h1 := hv.isFaceOf.mem_of_smul_add_mem (sub_mem_feasibleDirs hy₁)
          (K.smul_mem hb.le (sub_mem_feasibleDirs hy₂)) ha hray_sum
        obtain ⟨r₁, hr₁_nn, hr₁_le, hy₁_eq⟩ := hray_mem hy₁ h1
        have hmem_seg (r : ℝ) (hr_nn : 0 ≤ r) (hr_le : r ≤ t₀) : f r ∈ segment ℝ xStar x' := by
          refine ⟨1 - r / t₀, r / t₀, sub_nonneg.mpr ((div_le_one ht₀_pos).mpr hr_le),
            div_nonneg hr_nn ht₀_pos.le, sub_add_cancel _ _, ?_⟩
          simp only [f, x', smul_add, smul_smul]
          rw [div_mul_cancel₀ _ ht₀_pos.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
        rw [hy₁_eq]
        exact hmem_seg r₁ hr₁_nn hr₁_le
    · rw [Convex.affineDim_def, vectorSpan_segment, vsub_eq_sub,
        finrank_span_singleton (sub_ne_zero.mpr hx'ne)]
  refine ⟨t₀, ht₀_pos, x', hx'_ext, hx'ne, hedge, ?_⟩
  simp [x', f]

/-- For a convex polytope `X` and an extreme point `xStar ∈ X.extremePoints ℝ`, the extremal ray
generators of `feasibleCone hX.convex (extremePoints_subset hxStar)` are precisely the positive
scalar multiples of extreme directions `δ ∈ extremalDirs X xStar`. -/
theorem isExtremalRayGen_feasibleCone_iff {X : Set E} (hX : Convex.IsPolytope X) {xStar : E}
    (hxStar : xStar ∈ X.extremePoints ℝ) {v : E} :
    (feasibleCone hX.convex (extremePoints_subset hxStar)).IsExtremalRayGen v ↔
      ∃ δ ∈ extremalDirs X xStar, ∃ t : ℝ, 0 < t ∧ v = t • δ := by
  let K := feasibleCone hX.convex (extremePoints_subset hxStar)
  constructor
  · intro hv
    obtain ⟨s, hs_pos, hsv⟩ := exists_pos_smul_mem_extremalDirs_of_isExtremalRayGen hX hxStar hv
    exact ⟨s • v, hsv, s⁻¹, inv_pos.mpr hs_pos, (inv_smul_smul₀ hs_pos.ne' v).symm⟩
  · rintro ⟨δ, hδ, t, ht_pos, rfl⟩
    rw [PointedCone.isExtremalRayGen_smul_iff ht_pos]
    obtain ⟨x', hx', hx'ne, hedge, rfl⟩ := hδ
    have hδK : x' - xStar ∈ K := sub_mem_feasibleDirs (extremePoints_subset hx')
    have hδ_ne : x' - xStar ≠ 0 := sub_ne_zero.mpr hx'ne
    refine (PointedCone.isExtremalRayGen_iff_forall_add_mem hδK hδ_ne).mpr ?_
    have h_mem_ray : ∀ ⦃u w : E⦄, u ∈ K → w ∈ K → u + w ∈ (ℝ ∙₊ (x' - xStar)) →
        u ∈ (ℝ ∙₊ (x' - xStar)) := by
      intro u w hu hw huw
      obtain ⟨ε₁, hε₁, hm₁⟩ := hu
      obtain ⟨ε₂, hε₂, hm₂⟩ := hw
      obtain ⟨r, hr_nn, hr_eq⟩ := PointedCone.mem_hull_singleton.mp huw
      let s : ℝ := min (min ε₁ ε₂) (1 / (r + 1))
      have hr1_pos : 0 < r + 1 := by linarith
      have hs_pos : 0 < s := lt_min (lt_min hε₁ hε₂) (one_div_pos.mpr hr1_pos)
      have hsr_le : s * r ≤ 1 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hr_nn).trans
          (by rw [one_div_mul_eq_div]; exact (div_le_one hr1_pos).mpr (by linarith))
      have hp₁ := mem_add_smul_of_le hX.convex (extremePoints_subset hxStar) hε₁ hm₁ hs_pos.le
        ((min_le_left _ _).trans (min_le_left _ _))
      have hp₂ := mem_add_smul_of_le hX.convex (extremePoints_subset hxStar) hε₂ hm₂ hs_pos.le
        ((min_le_left _ _).trans (min_le_right _ _))
      have hz_seg : (1 - (1 / 2 : ℝ)) • (xStar + s • u) + (1 / 2 : ℝ) • (xStar + s • w) ∈
          segment ℝ xStar x' := by
        refine ⟨1 - (s * r) / 2, (s * r) / 2, by linarith, by positivity, sub_add_cancel _ _, ?_⟩
        calc (1 - (s * r) / 2) • xStar + ((s * r) / 2) • x'
            = xStar + (s / 2) • (r • (x' - xStar)) := by simp only [smul_sub, smul_smul]; module
          _ = (1 - (1 / 2 : ℝ)) • (xStar + s • u) + (1 / 2 : ℝ) • (xStar + s • w) := by
              rw [hr_eq]; simp only [smul_add, smul_smul]; module
      obtain ⟨a, b, ha, hb, hab, hseg_eq⟩ := hedge.1.mem_left_of_open_combo hp₁ hp₂
        ⟨by norm_num, by norm_num⟩ hz_seg
      have hsu : s • u = b • (x' - xStar) := by
        calc s • u = (a • xStar + b • x') - (a + b) • xStar := by
              rw [hseg_eq, hab, one_smul, add_sub_cancel_left]
          _ = b • (x' - xStar) := by simp only [add_smul, smul_sub]; abel
      refine PointedCone.mem_hull_singleton.mpr
        ⟨s⁻¹ * b, mul_nonneg (inv_nonneg.mpr hs_pos.le) hb, ?_⟩
      rw [← smul_smul, ← hsu, inv_smul_smul₀ hs_pos.ne']
    exact fun u w hu hw huw ↦ ⟨h_mem_ray hu hw huw, h_mem_ray hw hu (by rwa [add_comm])⟩

/-- For a convex polytope `X` and an extreme point `xStar ∈ X.extremePoints ℝ`, the feasible
directions cone `feasibleDirs X xStar` equals `PointedCone.hull ℝ (extremalDirs X xStar)`. -/
theorem feasibleDirs_eq_hull_extremalDirs {X : Set E} (hX : Convex.IsPolytope X) {xStar : E}
    (hxStar : xStar ∈ X.extremePoints ℝ) :
    feasibleDirs X xStar = (PointedCone.hull ℝ (extremalDirs X xStar) : Set E) := by
  let K := feasibleCone hX.convex (extremePoints_subset hxStar)
  obtain ⟨s, hs_gen, hK_eq⟩ := PointedCone.FG.eq_hull_extremalRayGens
    (feasibleCone_fg hX hxStar.1) (feasibleCone_salient hX hxStar)
  refine Subset.antisymm ?_ fun x hx ↦
    (Submodule.span_le (p := K)).mpr (extremalDirs_subset_feasibleDirs X xStar) hx
  intro δ hδ
  change δ ∈ feasibleCone hX.convex (extremePoints_subset hxStar) at hδ
  rw [hK_eq] at hδ
  refine Submodule.span_le.mpr (fun v hv ↦ ?_) hδ
  obtain ⟨d, hd, t, ht_pos, rfl⟩ := (isExtremalRayGen_feasibleCone_iff hX hxStar).mp (hs_gen v hv)
  exact PointedCone.smul_mem _ ht_pos.le (PointedCone.subset_hull hd)

/-- Membership in `feasibleDirs X xStar` at an extreme point `xStar` of a convex polytope `X` is
equivalent to being a finite nonnegative linear combination of elements of
`extremalDirs X xStar`. -/
theorem mem_feasibleDirs_iff_exists_sum_extremalDirs {X : Set E} (hX : Convex.IsPolytope X)
    {xStar : E} (hxStar : xStar ∈ X.extremePoints ℝ) {δ : E} :
    δ ∈ feasibleDirs X xStar ↔
      ∃ (s : Finset E) (w : E → ℝ),
        (s : Set E) ⊆ extremalDirs X xStar ∧ (∀ d ∈ s, 0 ≤ w d) ∧ δ = ∑ d ∈ s, w d • d := by
  classical
  rw [feasibleDirs_eq_hull_extremalDirs hX hxStar]
  constructor
  · intro hδ
    obtain ⟨w, hw_supp, hw_nn, rfl⟩ := PointedCone.mem_hull_set.mp hδ
    exact ⟨w.support, w, hw_supp, fun d _ ↦ hw_nn d, rfl⟩
  · rintro ⟨s, w, hs, hw_nn, rfl⟩
    exact Submodule.sum_mem _ fun d hd ↦
      PointedCone.smul_mem _ (hw_nn d hd) (PointedCone.subset_hull (hs hd))

end PolytopeFeasibleConicHull

section OptimalityCones

section BasicOptCone

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Optimality cone** of `X` at `xStar`: cost vectors `c` for which `xStar ∈ optimalSet X c`. -/
def optCone (X : Set E) (xStar : E) : Set E := {c | xStar ∈ optimalSet X c}

/-- Definitional unfolding of `optCone`. -/
theorem optCone_def (X : Set E) (xStar : E) :
    optCone X xStar = {c | xStar ∈ optimalSet X c} := rfl

/-- Membership characterization for `optCone`. -/
@[simp, grind =]
theorem mem_optCone_iff {X : Set E} {xStar c : E} :
    c ∈ optCone X xStar ↔ xStar ∈ optimalSet X c := Iff.rfl

/-- Face of `optCone X xStar` orthogonal to `δ`. -/
def optConeFace (X : Set E) (xStar δ : E) : Set E := optCone X xStar ∩ {c | ⟪c, δ⟫_ℝ = 0}

/-- Definitional unfolding of `optConeFace`. -/
theorem optConeFace_def (X : Set E) (xStar δ : E) :
    optConeFace X xStar δ = optCone X xStar ∩ {c | ⟪c, δ⟫_ℝ = 0} := rfl

/-- Membership characterization for `optConeFace`. -/
@[simp, grind =]
theorem mem_optConeFace_iff {X : Set E} {xStar δ c : E} :
    c ∈ optConeFace X xStar δ ↔ c ∈ optCone X xStar ∧ ⟪c, δ⟫_ℝ = 0 := Iff.rfl

/-- `optCone X xStar` is the negation of `Convex.normalCone X {xStar}`. -/
theorem optCone_eq_neg_normalCone (X : Set E) (xStar : E) :
    optCone X xStar = -Convex.normalCone X {xStar} := by
  ext c
  simp only [mem_optCone_iff, Set.mem_neg, Convex.mem_normalCone_iff,
    Set.singleton_subset_iff, optimalSet_eq_supportFaceSet_neg]

/-- `optCone X xStar` is closed. -/
theorem isClosed_optCone (X : Set E) (xStar : E) : IsClosed (optCone X xStar) := by
  rw [optCone_eq_neg_normalCone]
  exact (Convex.isClosed_normalCone X {xStar}).neg

/-- `optCone X xStar` is convex. -/
theorem convex_optCone (X : Set E) (xStar : E) : Convex ℝ (optCone X xStar) := by
  rw [optCone_eq_neg_normalCone]
  exact (Convex.convex_normalCone X {xStar}).neg

/-- `0` lies in `optCone X xStar` whenever `xStar ∈ X`. -/
theorem zero_mem_optCone {X : Set E} {xStar : E} (hx : xStar ∈ X) : (0 : E) ∈ optCone X xStar := by
  simp [hx]

/-- `optCone X xStar` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_optCone {X : Set E} {xStar c : E} {r : ℝ} (hr : 0 ≤ r)
    (hc : c ∈ optCone X xStar) : r • c ∈ optCone X xStar := by
  rw [optCone_eq_neg_normalCone, Set.mem_neg] at hc ⊢
  rw [← smul_neg]
  exact Convex.smul_mem_normalCone hr hc

/-- `optCone X xStar` is closed under vector addition. -/
theorem add_mem_optCone {X : Set E} {xStar c₁ c₂ : E}
    (hc₁ : c₁ ∈ optCone X xStar) (hc₂ : c₂ ∈ optCone X xStar) :
    c₁ + c₂ ∈ optCone X xStar := by
  rw [optCone_eq_neg_normalCone, Set.mem_neg] at hc₁ hc₂ ⊢
  rw [neg_add]
  exact Convex.add_mem_normalCone hc₁ hc₂

/-- Pointwise inner-product characterization of `optCone X xStar` via `feasibleDirs X xStar`. -/
theorem mem_optCone_iff_forall_feasibleDirs {X : Set E} {xStar : E} (hx : xStar ∈ X) {c : E} :
    c ∈ optCone X xStar ↔ ∀ δ ∈ feasibleDirs X xStar, 0 ≤ ⟪c, δ⟫_ℝ := by
  constructor
  · intro hc δ ⟨ε, hε, hmem⟩
    have hle := hc.2 (xStar + ε • δ) hmem
    rw [inner_add_right, real_inner_smul_right] at hle
    have hmul : 0 ≤ ε * ⟪c, δ⟫_ℝ := by linarith
    exact nonneg_of_mul_nonneg_right hmul hε
  · intro hfd
    refine ⟨hx, fun y hy ↦ ?_⟩
    have h0 := hfd (y - xStar) (sub_mem_feasibleDirs hy)
    rw [inner_sub_right, sub_nonneg] at h0
    exact h0

end BasicOptCone

section NormedOptCone

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a nonempty convex polytope `X`, the optimality cones of its extreme points cover the entire
space `E`. -/
theorem iUnion_optCone_eq_univ {X : Set E} (hX : Convex.IsPolytope X) (hXne : X.Nonempty) :
    (⋃ xStar ∈ X.extremePoints ℝ, optCone X xStar) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun c ↦ ?_
  obtain ⟨y, hy⟩ := optimalSet_nonempty hX.isCompact hXne c
  have hconv : optimalSet X c = convexHull ℝ (X.extremePoints ℝ ∩ optimalSet X c) :=
    optimalSet_eq_convexHull_extremePoints hX c
  have hne : (X.extremePoints ℝ ∩ optimalSet X c).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, convexHull_empty] at hconv
    rw [hconv] at hy
    exact hy
  obtain ⟨xStar, hxStar, hxopt⟩ := hne
  exact Set.mem_iUnion₂.mpr ⟨xStar, hxStar, hxopt⟩

/-- **Cone equivalence**: for any convex polytope `X`, two cost vectors `c, c'` share the same
optimal solution set iff they belong to the same optimality cones `optCone X xStar` over all
extreme points `xStar ∈ X.extremePoints ℝ`. -/
theorem cone_equivalence {X : Set E} (hX : Convex.IsPolytope X) (c c' : E) :
    optimalSet X c = optimalSet X c' ↔
      ∀ xStar ∈ X.extremePoints ℝ, (c ∈ optCone X xStar ↔ c' ∈ optCone X xStar) := by
  constructor
  · intro heq xStar _
    simp [mem_optCone_iff, heq]
  · intro hcones
    rw [optimalSet_eq_convexHull_extremePoints hX c, optimalSet_eq_convexHull_extremePoints hX c']
    congr 1
    ext xStar
    exact and_congr_right fun hxStar ↦ hcones xStar hxStar

end NormedOptCone

section FiniteDimOptCone

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `optCone X xStar` equals the dual cone of `feasibleDirs X xStar` under the inner-product
pairing. -/
theorem optCone_eq_dual_feasibleDirs {X : Set E} {xStar : E} (hx : xStar ∈ X) :
    optCone X xStar =
      (PointedCone.dual
        ((ContinuousLinearMap.coeLM ℝ).comp (InnerProductSpace.toDual ℝ E).toLinearMap)
        (feasibleDirs X xStar) : Set E) := by
  ext c
  rw [mem_optCone_iff_forall_feasibleDirs hx, SetLike.mem_coe, PointedCone.mem_dual]
  refine ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h δ hδ
  · simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h hδ

/-- For an extreme point `xStar` of a convex polytope `X`, `c ∈ optCone X xStar` iff
`0 ≤ ⟪c, δ⟫_ℝ` for every extreme direction `δ ∈ extremalDirs X xStar`. -/
theorem mem_optCone_iff_forall_extremalDirs {X : Set E} (hX : Convex.IsPolytope X) {xStar : E}
    (hxStar : xStar ∈ X.extremePoints ℝ) {c : E} :
    c ∈ optCone X xStar ↔ ∀ δ ∈ extremalDirs X xStar, 0 ≤ ⟪c, δ⟫_ℝ := by
  rw [mem_optCone_iff_forall_feasibleDirs (extremePoints_subset hxStar),
    feasibleDirs_eq_hull_extremalDirs hX hxStar]
  refine ⟨fun h δ hδ ↦ h δ (PointedCone.subset_hull hδ), fun h δ hδ ↦ ?_⟩
  induction hδ using Submodule.span_induction with
  | mem d hd => exact h d hd
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right]; exact add_nonneg hx hy
  | smul r x _ hx =>
    rw [← Nonneg.coe_smul, real_inner_smul_right]
    exact mul_nonneg r.2 hx

/-- **Existence of unique argmin**: for every extreme point `xStar` of a convex polytope `X`,
there exists a cost vector `c` whose unique minimizer on `X` is `xStar` (and hence `0 < ⟪c, δ⟫_ℝ`
for every `δ ∈ extremalDirs X xStar`). -/
theorem exists_unique_argmin {X : Set E} (hX : Convex.IsPolytope X) {xStar : E}
    (hxStar : xStar ∈ X.extremePoints ℝ) :
    ∃ c : E, optimalSet X c = {xStar} ∧ ∀ δ ∈ extremalDirs X xStar, 0 < ⟪c, δ⟫_ℝ := by
  have hface : Convex.IsFace X ({xStar} : Set E) :=
    (hX.isFace_iff_isExtreme (convex_singleton xStar)).mpr (isExtreme_singleton.mpr hxStar)
  obtain ⟨u, hu⟩ := (Convex.isFace_iff_exists_supportFaceSet (singleton_nonempty xStar)).mp hface
  refine ⟨-u, ?_, fun δ hδ ↦ ?_⟩
  · rw [optimalSet_eq_supportFaceSet_neg, neg_neg, ← hu]
  · obtain ⟨x', hx', hx'ne, _, rfl⟩ := hδ
    have hxStar_opt : xStar ∈ optimalSet X (-u) := by
      rw [optimalSet_eq_supportFaceSet_neg, neg_neg, ← hu]; exact mem_singleton xStar
    have hle : ⟪-u, xStar⟫_ℝ ≤ ⟪-u, x'⟫_ℝ := hxStar_opt.2 x' (extremePoints_subset hx')
    have hlt : ⟪-u, xStar⟫_ℝ < ⟪-u, x'⟫_ℝ := lt_of_le_of_ne hle fun heq ↦ by
      have hx'_opt : x' ∈ optimalSet X (-u) :=
        ⟨extremePoints_subset hx', fun y hy ↦ heq ▸ hxStar_opt.2 y hy⟩
      rw [optimalSet_eq_supportFaceSet_neg, neg_neg, ← hu, mem_singleton_iff] at hx'_opt
      exact hx'ne hx'_opt
    rwa [inner_sub_right, sub_pos]

end FiniteDimOptCone

end OptimalityCones

section RelevantAndReachable

section RelevantNormed

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Set of **relevant extreme directions** `Δ(X, C)`: extreme directions `δ ∈ extremalDirs X xStar`
whose induced face `optConeFace X xStar δ` meets `C`. -/
def relevantExtremalDirs (X C : Set E) : Set E :=
  {δ | ∃ xStar ∈ X.extremePoints ℝ,
    δ ∈ extremalDirs X xStar ∧ (optConeFace X xStar δ ∩ C).Nonempty}

/-- Definitional unfolding of `relevantExtremalDirs`. -/
theorem relevantExtremalDirs_def (X C : Set E) :
    relevantExtremalDirs X C =
      {δ | ∃ xStar ∈ X.extremePoints ℝ,
        δ ∈ extremalDirs X xStar ∧ (optConeFace X xStar δ ∩ C).Nonempty} := rfl

/-- Membership characterization for `relevantExtremalDirs`. -/
@[simp, grind =]
theorem mem_relevantExtremalDirs_iff {X C : Set E} {δ : E} :
    δ ∈ relevantExtremalDirs X C ↔
      ∃ xStar ∈ X.extremePoints ℝ,
        δ ∈ extremalDirs X xStar ∧ (optConeFace X xStar δ ∩ C).Nonempty := Iff.rfl

/-- For a convex polytope `X`, `relevantExtremalDirs X C` is finite. -/
theorem relevantExtremalDirs_finite {X : Set E} (hX : Convex.IsPolytope X) (C : Set E) :
    (relevantExtremalDirs X C).Finite := by
  refine (hX.extremePoints_finite.biUnion fun xStar _ ↦ extremalDirs_finite hX xStar).subset ?_
  rintro δ ⟨xStar, hxStar, hδ, _⟩
  exact Set.mem_iUnion₂.mpr ⟨xStar, hxStar, hδ⟩

end RelevantNormed

section ReachableSeminormed

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Set of **reachable optimal solutions** `X⋆(C)`: union of `optimalSet X c` over all `c ∈ C`. -/
def reachableSols (X C : Set E) : Set E := ⋃ c ∈ C, optimalSet X c

/-- Definitional unfolding of `reachableSols`. -/
theorem reachableSols_def (X C : Set E) :
    reachableSols X C = ⋃ c ∈ C, optimalSet X c := rfl

/-- Membership characterization for `reachableSols`. -/
@[simp, grind =]
theorem mem_reachableSols_iff {X C : Set E} {x : E} :
    x ∈ reachableSols X C ↔ ∃ c ∈ C, x ∈ optimalSet X c := by
  rw [reachableSols_def, Set.mem_iUnion₂]
  simp only [exists_prop]

/-- Every reachable solution belongs to `X`. -/
theorem reachableSols_subset (X C : Set E) : reachableSols X C ⊆ X :=
  Set.iUnion₂_subset fun c _ ↦ optimalSet_subset X c

end ReachableSeminormed

end RelevantAndReachable

end FeasibleAndExtremalDirs

section FeasibleDirsSpan

private lemma exists_strict_pos_active_point {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ stdPolyhedron A b) :
    ∃ xbar ∈ stdPolyhedron A b, ∀ i ∈ activeIndices (stdPolyhedron A b), 0 < xbar i := by
  classical
  let X := stdPolyhedron A b
  let S : Finset (Fin d) := Finset.univ.filter (· ∈ activeIndices X)
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨x, hx, fun i hi ↦ ?_⟩
    exact False.elim (Finset.notMem_empty i (hSe ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
  have hex : ∀ i : Fin d, i ∈ S → ∃ y ∈ X, 0 < y i := fun i hi ↦ by
    obtain ⟨y, hy, hyi⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨y, hy, lt_of_le_of_ne (hy.2 i) hyi.symm⟩
  choose y hyX hy_pos using fun i : {i // i ∈ S} ↦ hex i.1 i.2
  let k : ℝ := (S.card : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  let pts : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ if hi : i ∈ S then y ⟨i, hi⟩ else x
  let hSc_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  let avg : EuclideanSpace ℝ (Fin d) := (S.card : ℝ)⁻¹ • ∑ i ∈ S, pts i
  let xbar : EuclideanSpace ℝ (Fin d) := k⁻¹ • x + ((S.card : ℝ) * k⁻¹) • avg
  have hxbar_mem : xbar ∈ X := by
    have havg_mem : avg ∈ X := by
      dsimp [avg]
      rw [Finset.smul_sum]
      refine (convex_stdPolyhedron A b).sum_mem (fun _ _ ↦ inv_nonneg.mpr hSc_pos.le)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hSc_pos.ne']) fun i hi ↦ ?_
      dsimp [pts]; rw [dite_eq_left_of_eq_true (eq_true hi)]; exact hyX ⟨i, hi⟩
    have hsum_coeff : k⁻¹ + (S.card : ℝ) * k⁻¹ = 1 := by dsimp [k]; field_simp; ring
    exact (convex_stdPolyhedron A b) hx havg_mem (inv_nonneg.mpr hk_pos.le)
      (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hk_pos.le)) hsum_coeff
  refine ⟨xbar, hxbar_mem, fun i hi ↦ ?_⟩
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hpts_nn : ∀ j ∈ S, 0 ≤ pts j i := fun j hj ↦ by
    dsimp [pts]; rw [dite_eq_left_of_eq_true (eq_true hj)]; exact (hyX ⟨j, hj⟩).2 i
  have hterm_pos : 0 < pts i i := by
    dsimp [pts]; rw [dite_eq_left_of_eq_true (eq_true hiS)]; exact hy_pos ⟨i, hiS⟩
  have hle_sum : pts i i ≤ ∑ j ∈ S, pts j i := Finset.single_le_sum hpts_nn hiS
  have hxbar_i : xbar i = k⁻¹ * (x i + ∑ j ∈ S, pts j i) := by
    change (k⁻¹ • x + ((S.card : ℝ) * k⁻¹) • ((S.card : ℝ)⁻¹ • ∑ j ∈ S, pts j)).ofLp i = _
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    field_simp [hSc_pos.ne']
  rw [hxbar_i]
  exact mul_pos (inv_pos.mpr hk_pos) (by linarith [hx.2 i])

/-- For any `x ∈ stdPolyhedron A b`, there exists a basis of
`activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A` contained in
`feasibleDirs (stdPolyhedron A b) x`. -/
theorem exists_basis_feasibleDirs_stdPolyhedron {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ stdPolyhedron A b) :
    ∃ (r : ℕ) (B : Module.Basis (Fin r) ℝ
      ↥(activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A)),
      ∀ k : Fin r, (B k : EuclideanSpace ℝ (Fin d)) ∈ feasibleDirs (stdPolyhedron A b) x := by
  classical
  let X := stdPolyhedron A b
  let W := activeCoordSpan X ⊓ matKerSubmodule A
  obtain ⟨xbar, hxbar, hxbar_pos⟩ := exists_strict_pos_active_point hx
  let B₀ : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := Module.finBasis ℝ W
  let r : ℕ := Module.finrank ℝ W
  let v : Fin r → EuclideanSpace ℝ (Fin d) := fun k ↦ (B₀ k : EuclideanSpace ℝ (Fin d))
  let S : Finset (Fin d) := Finset.univ.filter (· ∈ activeIndices X)
  let M : ℝ := 1 + ∑ k : Fin r, ∑ i ∈ S, |v k i| / xbar i
  have hterm_nn : ∀ k : Fin r, ∀ i ∈ S, 0 ≤ |v k i| / xbar i := fun k i hi ↦
    div_nonneg (abs_nonneg _) (hxbar_pos i (Finset.mem_filter.mp hi).2).le
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i hi ↦ hterm_nn k i hi)
  let diffW : W := ⟨xbar - x, sub_mem_activeCoordSpan_inf_matKerSubmodule hxbar hx⟩
  let β : Fin r → ℝ := fun k ↦ B₀.repr diffW k
  let βsum : ℝ := ∑ k : Fin r, β k
  let η : ℝ := if M⁻¹ = -βsum then M⁻¹ / 2 else M⁻¹
  have hη_pos : 0 < η := by
    dsimp [η]; split_ifs
    · exact half_pos (inv_pos.mpr hM_pos)
    · exact inv_pos.mpr hM_pos
  have hη_le : η ≤ M⁻¹ := by
    dsimp [η]; split_ifs
    · exact half_le_self (inv_nonneg.mpr hM_pos.le)
    · exact le_rfl
  have hη_ne : η ≠ -βsum := by
    dsimp [η]; split_ifs with h
    · intro heq; rw [← h] at heq; linarith [inv_pos.mpr hM_pos]
    · exact h
  let δW : Fin r → W := fun k ↦ diffW + η • B₀ k
  have hδ_mem : ∀ k : Fin r, (δW k : EuclideanSpace ℝ (Fin d)) ∈ feasibleDirs X x := by
    intro k
    refine ⟨1, zero_lt_one, ?_⟩
    have hpt : x + (1 : ℝ) • (δW k : EuclideanSpace ℝ (Fin d)) = xbar + η • v k := by
      simp only [one_smul, δW, Submodule.coe_add, Submodule.coe_smul, diffW, v]
      abel
    rw [hpt, mem_stdPolyhedron_iff]
    have hvW : v k ∈ W := (B₀ k).2
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        hxbar.1, (mem_matKerSubmodule_iff.mp hvW.2), smul_zero, add_zero]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ activeIndices X
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hle_M : |v k i| / xbar i ≤ M := by
          have h1 : |v k i| / xbar i ≤ ∑ j ∈ S, |v k j| / xbar j :=
            Finset.single_le_sum (hterm_nn k) hiS
          have h2 : ∑ j ∈ S, |v k j| / xbar j ≤
              ∑ k' : Fin r, ∑ j ∈ S, |v k' j| / xbar j :=
            Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun j hj ↦ hterm_nn k' j hj)
              (Finset.mem_univ k)
          dsimp [M]; linarith
        have hmul : η * |v k i| ≤ xbar i := by
          have h1 : η * |v k i| ≤ M⁻¹ * |v k i| := mul_le_mul_of_nonneg_right hη_le (abs_nonneg _)
          have h2 : M⁻¹ * |v k i| ≤ xbar i := by
            rw [inv_mul_le_iff₀ hM_pos]
            exact (div_le_iff₀ (hxbar_pos i hi)).mp hle_M
          exact h1.trans h2
        have hneg : -(η * v k i) ≤ η * |v k i| := by
          rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hη_pos.le
        linarith
      · have hv0 : v k i = 0 := mem_activeCoordSpan_iff.mp hvW.1 i hi
        rw [hv0, mul_zero, add_zero]
        exact hxbar.2 i
  have hli : LinearIndependent ℝ δW := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum
    have hdiff_eq : diffW = ∑ k : Fin r, β k • B₀ k := by simp [β]
    have hsum' : ∑ k : Fin r, ((∑ j : Fin r, α j) * β k + η * α k) • B₀ k = 0 := by
      calc ∑ k : Fin r, ((∑ j : Fin r, α j) * β k + η * α k) • B₀ k
          = (∑ j : Fin r, α j) • (∑ k : Fin r, β k • B₀ k) +
              η • (∑ k : Fin r, α k • B₀ k) := by
            simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
        _ = (∑ j : Fin r, α j) • diffW + ∑ k : Fin r, α k • (η • B₀ k) := by
            rw [← hdiff_eq, Finset.smul_sum]
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm, ← smul_smul]
        _ = ∑ k : Fin r, α k • (diffW + η • B₀ k) := by
            simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
        _ = 0 := hsum
    have hcoeff : ∀ k : Fin r, (∑ j : Fin r, α j) * β k + η * α k = 0 :=
      Fintype.linearIndependent_iff.mp B₀.linearIndependent _ hsum'
    have htot : (∑ j : Fin r, α j) * (βsum + η) = 0 := by
      have hs := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) ↦ hcoeff k)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const_zero] at hs
      calc (∑ j : Fin r, α j) * (βsum + η)
          = (∑ j : Fin r, α j) * (∑ k : Fin r, β k) + η * ∑ k : Fin r, α k := by
            dsimp [βsum]; ring
        _ = 0 := hs
    have hsumα0 : ∑ j : Fin r, α j = 0 :=
      (mul_eq_zero.mp htot).resolve_right (fun h ↦ hη_ne (by linarith))
    intro k
    have hk := hcoeff k
    rw [hsumα0, zero_mul, zero_add] at hk
    exact (mul_eq_zero.mp hk).resolve_left hη_pos.ne'
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range δW) :=
    le_of_eq (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Fintype.card_fin])).symm
  refine ⟨r, Module.Basis.mk hli hspan_top, fun k ↦ ?_⟩
  change ((Module.Basis.mk hli hspan_top k : W) : EuclideanSpace ℝ (Fin d)) ∈
    feasibleDirs (stdPolyhedron A b) x
  rw [Module.Basis.mk_apply]
  exact hδ_mem k

/-- **Span of feasible directions**: for any `x ∈ stdPolyhedron A b`, the linear span of
`feasibleDirs (stdPolyhedron A b) x` equals
`activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A`. -/
theorem feasibleDirs_span_eq {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ stdPolyhedron A b) :
    Submodule.span ℝ (feasibleDirs (stdPolyhedron A b) x) =
      activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A := by
  refine le_antisymm (Submodule.span_le.mpr (feasibleDirs_subset_active_inter_ker hx)) ?_
  obtain ⟨r, B, hB⟩ := exists_basis_feasibleDirs_stdPolyhedron hx
  intro w hw
  have hrep := B.sum_repr ⟨w, hw⟩
  have hw_eq : w = ∑ k : Fin r, B.repr ⟨w, hw⟩ k • (B k : EuclideanSpace ℝ (Fin d)) := by
    have hval := congrArg Subtype.val hrep.symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using hval
  rw [hw_eq]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (hB k))

/-- **Span of extreme directions**: for any bounded `stdPolyhedron A b` and any extreme point
`xStar ∈ (stdPolyhedron A b).extremePoints ℝ`, the linear span of
`extremalDirs (stdPolyhedron A b) xStar` equals
`activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A`. -/
theorem extremalDirs_span_eq {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    (hbdd : Bornology.IsBounded (stdPolyhedron A b))
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ (stdPolyhedron A b).extremePoints ℝ) :
    Submodule.span ℝ (extremalDirs (stdPolyhedron A b) xStar) =
      activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A := by
  have hpoly : Convex.IsPolytope (stdPolyhedron A b) :=
    isPolytope_of_stdPolyhedron ⟨xStar, extremePoints_subset hxStar⟩ hbdd
  rw [← feasibleDirs_span_eq (extremePoints_subset hxStar),
    feasibleDirs_eq_hull_extremalDirs hpoly hxStar,
    Submodule.span_span_of_tower (Nonneg ℝ) ℝ]

end FeasibleDirsSpan

end Papers.arxiv_2602_15365
