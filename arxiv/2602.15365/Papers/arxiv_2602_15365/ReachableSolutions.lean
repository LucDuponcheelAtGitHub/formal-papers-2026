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

public import PaperLib.Geometry.Convex.Polytope.EdgeDirections
public import Papers.arxiv_2602_15365.Characterization
public import Papers.arxiv_2602_15365.QuerySelection

import Mathlib.Analysis.Convex.Between
import TauCeti.Analysis.Convex.Extreme

/-!
# Reachable Optimal Solutions and C-Strong Connectivity

This module formalizes the reachable-solution characterization of sufficient datasets
(Section 3.3: Definition 6, Theorem 2, Theorem 3, and the repaired MIP corollary, Corollary 1),
together with the end-to-end sufficiency bridges for `QuerySelection.lean`:

1. **Pseudo-continuity of `optimalSet`**:
   `pseudo_continuity_argmin`.
2. **Neighboring extreme points and `C`-strong connectivity**:
   `AreNeighbors`, `areNeighbors_iff_areAdjacentVertices`,
   `mem_vertexEdgeDirs_iff_mem_extremalDirs`, `AreCStrongNeighbors`, `ConnectedByNeighbors`,
   `StronglyConnectedIn`, `isConnectedExtremeSet_of_isPolytope` (1-skeleton connectivity of
   convex polytopes via simplex-pivot descent), `optimalSet_extremePoints_cStronglyConnected`,
   and `reachableSols_cStronglyConnected`.
3. **Span equality and dual-polytope characterization** (`\label{thm:span delta is dir x}`,
repaired `\label{cor:MIP-sufficiency}`):
   `span_relevantExtremalDirs_eq_vectorSpan_reachableSols`,
   `vectorSpan_reachableSols_univ_stdPolyhedron`,
   `isSufficientDataset_iff_reachableSols_of_isRelativelyOpen_convex`,
   `isSufficientTuple_iff_reachableSols_of_isRelativelyOpen_convex`, and
   `isSufficientDataset_binary_iff`.
4. **End-to-end query-selection sufficiency and lower bounds**: Lemma 2
   (`missingInfoSet_le_card_of_isSufficientDataset`, `missingInfoSet_le_of_isSufficientTuple`),
   bridges connecting `basisQuerySet`, `extremePointsQuerySet`, `vecSpaceQuerySet`,
   `relOpenMinimalCover`, and convex query sets
   (`convex_exists_isSufficientDataset_card_le_add_one`) to `IsSufficientDataset`.

## Source correspondence

Source: `OR_arxiv-4.tex` (`arXiv:2602.15365v1`, Section 3.3,
Section 4.2, and Appendix B).
- Appendix B.5, Lemma 5: `pseudo_continuity_argmin`.
- Appendix B.5, Definitions 9–10: `AreNeighbors`,
  `areNeighbors_def`, `areNeighbors_iff_isEdge`, `areNeighbors_symm`,
  `areNeighbors_iff_areAdjacentVertices`, `mem_vertexEdgeDirs_iff_mem_extremalDirs`,
  `AreCStrongNeighbors`, `areCStrongNeighbors_def`, `areCStrongNeighbors_symm`,
  `sub_mem_relevantExtremalDirs_of_areCStrongNeighbors`, `ConnectedByNeighbors`,
  `connectedByNeighbors_def`, `connectedByNeighbors_iff`, `connectedByNeighbors_refl`,
  `connectedByNeighbors_cons`, `StronglyConnectedIn`, `stronglyConnectedIn_def`,
  `stronglyConnectedIn_iff`, `stronglyConnectedIn_refl`, `stronglyConnectedIn_cons`,
  `stronglyConnectedIn_symm`, `stronglyConnectedIn_trans`, `IsConnectedExtremeSet`,
  `isConnectedExtremeSet_def`, `isConnectedExtremeSet_iff`, `IsCStronglyConnectedSet`,
  `isCStronglyConnectedSet_def`, `isCStronglyConnectedSet_iff`,
  `isConnectedExtremeSet_of_isPolytope`, `areNeighbors_of_isFace`.
- Appendix B.5, Lemma 6:
  `optimalSet_extremePoints_cStronglyConnected`.
- Appendix B.5, Lemma 7:
  `reachableSols_cStronglyConnected`.
- Section 3.3, Theorem 2, and Appendix B.5:
  `mem_optConeFace_add_extremalDir`, `relevantExtremalDirs_eq_cStrongNeighbor_diffs`,
  `span_relevantExtremalDirs_eq_vectorSpan_reachableSols`, and Section 3.2, Remark 2
  specialization `vectorSpan_reachableSols_univ_stdPolyhedron`.
- Section 3.3, Theorem 3:
  `isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex`,
  `isSufficientDataset_iff_reachableSols_of_isRelativelyOpen_convex`,
  `isSufficientTuple_iff_reachableSols_of_isRelativelyOpen_convex`.
- Section 3.3, Corollary 1, and Appendix B.6 (`\label{cor:MIP-sufficiency}`, repaired with
  `IsRelativelyOpen C` and `Convex ℝ C`): `binaryCube`, `mem_binaryCube_iff`, `binaryCube_finite`,
  `isSufficientDataset_binary_iff`, `isSufficientTuple_binary_iff`.
- Section 4.2, Lemma 2:
  `missingInfoSet_le_card_of_isSufficientDataset`, `missingInfoSet_le_of_isSufficientTuple`.
- Section 4.2.1–4.2.2 and Appendix C.5 (end-to-end sufficiency bridges for Algorithm 6,
  Algorithms 3 & 7, Algorithm 4 / Proposition 8, Corollary 2 / Algorithm 5 / Proposition 9, and
  convex query sets): `basisQuerySet_isSufficient`, `basisQuerySet_minimal_of_isOpen`,
  `extremePointsQuerySet_isSufficient`, `vecSpaceQuerySet_isSufficient`,
  `relOpenMinimalCover_isSufficient`, `convex_exists_isSufficient_card_le_add_one`,
  `convex_exists_isSufficientDataset_card_le_add_one`.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2602_15365

/-! ### 1. Pseudo-continuity of `optimalSet` (Appendix B.5, Lemma 5) -/

section PseudoContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pseudo-continuity of `optimalSet`**: for any
convex polytope `X` and cost vector `c`, there exists `ε > 0` such that every `c'` within
distance `ε` of `c` satisfies `optimalSet X c' ⊆ optimalSet X c`. -/
theorem pseudo_continuity_argmin {X : Set E} (hX : Convex.IsPolytope X) (c : E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c' : E, ‖c - c'‖ < ε → optimalSet X c' ⊆ optimalSet X c := by
  classical
  let S : Finset E := hX.extremePoints_finite.toFinset.filter (fun x ↦ x ∉ optimalSet X c)
  have hex : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ c' : E, ‖c - c'‖ < r → x ∉ optimalSet X c' := by
    intro x hx
    have hx_nopt : c ∉ optCone X x := (Finset.mem_filter.mp hx).2
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.mp (isClosed_optCone X x).isOpen_compl c hx_nopt
    refine ⟨r, hr_pos, fun c' hc' hopt ↦ ?_⟩
    have hc'_ball : c' ∈ Metric.ball c r := by
      rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact hr_ball hc'_ball hopt
  choose rad hrad_pos hrad_nopt using fun x : S ↦ hex x.1 x.2
  let radii : Finset ℝ := insert 1 (S.attach.image rad)
  let ε : ℝ := radii.min' (Finset.insert_nonempty 1 _)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact zero_lt_one
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr_img
      exact hrad_pos x
  refine ⟨ε, hε_pos, fun c' hc' ↦ ?_⟩
  rw [optimalSet_eq_convexHull_extremePoints hX c', optimalSet_eq_convexHull_extremePoints hX c]
  refine convexHull_mono fun x ⟨hx_ext, hx_opt'⟩ ↦ ⟨hx_ext, ?_⟩
  by_contra hx_nopt
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hX.extremePoints_finite.mem_toFinset.mpr hx_ext,
    hx_nopt⟩
  have hε_le : ε ≤ rad ⟨x, hxS⟩ := Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_attach S ⟨x, hxS⟩)))
  exact hrad_nopt ⟨x, hxS⟩ c' (hc'.trans_le hε_le) hx_opt'

end PseudoContinuity

/-! ### 2. Neighboring extreme points and C-strong connectivity (Appendix B.5) -/

section Connectivity

section ConnectivityDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two extreme points `x₁, x₂ ∈ X.extremePoints ℝ` are **neighbors** in `X` if `x₂ = x₁ + δ`
for some extreme direction `δ ∈ extremalDirs X x₁`. -/
def AreNeighbors (X : Set E) (x₁ x₂ : E) : Prop :=
  x₁ ∈ X.extremePoints ℝ ∧ x₂ ∈ X.extremePoints ℝ ∧ ∃ δ ∈ extremalDirs X x₁, x₂ = x₁ + δ

/-- Definitional unfolding of `AreNeighbors`. -/
theorem areNeighbors_def (X : Set E) (x₁ x₂ : E) :
    AreNeighbors X x₁ x₂ =
      (x₁ ∈ X.extremePoints ℝ ∧ x₂ ∈ X.extremePoints ℝ ∧
        ∃ δ ∈ extremalDirs X x₁, x₂ = x₁ + δ) := rfl

/-- Edge characterization of `AreNeighbors`: `x₁` and `x₂` are neighbors in `X` iff both are
distinct extreme points of `X` spanning an edge `Convex.IsEdge X (segment ℝ x₁ x₂)`. -/
theorem areNeighbors_iff_isEdge {X : Set E} {x₁ x₂ : E} :
    AreNeighbors X x₁ x₂ ↔
      x₁ ∈ X.extremePoints ℝ ∧ x₂ ∈ X.extremePoints ℝ ∧ x₁ ≠ x₂ ∧
        Convex.IsEdge X (segment ℝ x₁ x₂) := by
  constructor
  · rintro ⟨hx₁, hx₂, δ, ⟨x', -, hx'ne, hedge, rfl⟩, rfl⟩
    refine ⟨hx₁, hx₂, fun h ↦ hx'ne (by simpa using h.symm), ?_⟩
    simpa [add_sub_cancel_left] using hedge
  · rintro ⟨hx₁, hx₂, hxne, hedge⟩
    exact ⟨hx₁, hx₂, x₂ - x₁, ⟨x₂, hx₂, hxne.symm, hedge, rfl⟩, by abel⟩

/-- `AreNeighbors X` is symmetric. -/
theorem areNeighbors_symm {X : Set E} {x₁ x₂ : E} (h : AreNeighbors X x₁ x₂) :
    AreNeighbors X x₂ x₁ := by
  rw [areNeighbors_iff_isEdge] at h ⊢
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  simpa [segment_symm] using h.2.2.2

/-- `AreNeighbors` coincides with `Convex.AreAdjacentVertices`. -/
theorem areNeighbors_iff_areAdjacentVertices {X : Set E} {x₁ x₂ : E} :
    AreNeighbors X x₁ x₂ ↔ Convex.AreAdjacentVertices X x₁ x₂ := by
  rw [areNeighbors_iff_isEdge, Convex.areAdjacentVertices_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hxne ↦ ?_
  refine ⟨fun h ↦ h.1, fun hF ↦ ⟨hF, ⟨x₁, left_mem_segment ℝ x₁ x₂⟩, ?_⟩⟩
  rw [Convex.affineDim_def, ← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan, vectorSpan_pair, vsub_eq_sub]
  exact finrank_span_singleton (sub_ne_zero.mpr hxne)

private lemma left_mem_extremePoints_of_isFace_segment {X : Set E} {v x' : E}
    (hx'ne : x' ≠ v) (hF : Convex.IsFace X (segment ℝ v x')) :
    v ∈ X.extremePoints ℝ := by
  refine mem_extremePoints_iff_forall_segment.mpr ⟨hF.subset (left_mem_segment ℝ v x'), ?_⟩
  intro x₁ hx₁ x₂ hx₂ hvseg
  by_cases h1 : x₁ = v
  · exact Or.inl h1
  by_cases h2 : x₂ = v
  · exact Or.inr h2
  exfalso
  have hvopen : v ∈ openSegment ℝ x₁ x₂ := by
    rcases hvseg with ⟨a, b, ha, hb, hab, hv_eq⟩
    refine ⟨a, b, lt_of_le_of_ne ha ?_, lt_of_le_of_ne hb ?_, hab, hv_eq⟩
    · rintro rfl
      have hb1 : b = 1 := by linarith
      exact h2 (by simpa [hb1] using hv_eq)
    · rintro rfl
      have ha1 : a = 1 := by linarith
      exact h1 (by simpa [ha1] using hv_eq)
  have hx₁_seg : x₁ ∈ segment ℝ v x' :=
    hF.isExtreme.left_mem_of_mem_openSegment hx₁ hx₂ (left_mem_segment ℝ v x') hvopen
  have hx₂_seg : x₂ ∈ segment ℝ v x' :=
    hF.isExtreme.right_mem_of_mem_openSegment hx₁ hx₂ (left_mem_segment ℝ v x') hvopen
  rcases hx₁_seg with ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
  rcases hx₂_seg with ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩
  rcases hvopen with ⟨r, s, hr, hs, hrs, hcomb⟩
  have hdiff : (r * b₁ + s * b₂) • (x' - v) = 0 := by
    have h1' : (r * a₁ + s * a₂) • v + (r * b₁ + s * b₂) • x' = (1 : ℝ) • v := by
      calc (r * a₁ + s * a₂) • v + (r * b₁ + s * b₂) • x'
          = r • (a₁ • v + b₁ • x') + s • (a₂ • v + b₂ • x') := by module
        _ = v := hcomb
        _ = (1 : ℝ) • v := (one_smul ℝ v).symm
    have hsum1 : (r * a₁ + s * a₂) + (r * b₁ + s * b₂) = 1 := by
      calc (r * a₁ + s * a₂) + (r * b₁ + s * b₂)
          = r * (a₁ + b₁) + s * (a₂ + b₂) := by ring
        _ = r * 1 + s * 1 := by rw [hab₁, hab₂]
        _ = 1 := by linarith
    have hcoeff : r * a₁ + s * a₂ - 1 = -(r * b₁ + s * b₂) := by linarith
    calc (r * b₁ + s * b₂) • (x' - v)
        = (r * a₁ + s * a₂ - 1) • v + (r * b₁ + s * b₂) • x' := by rw [hcoeff]; module
      _ = ((r * a₁ + s * a₂) • v + (r * b₁ + s * b₂) • x') - (1 : ℝ) • v := by module
      _ = 0 := sub_eq_zero.mpr h1'
  have hzero : r * b₁ + s * b₂ = 0 :=
    (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hx'ne)
  have hb₁0 : b₁ = 0 := by nlinarith
  have ha₁1 : a₁ = 1 := by linarith
  exact h1 (by simp [ha₁1, hb₁0])

/-- Unit edge directions `Convex.vertexEdgeDirs X v` are precisely the normalized extreme
directions `‖δ‖⁻¹ • δ` for `δ ∈ extremalDirs X v`. -/
theorem mem_vertexEdgeDirs_iff_mem_extremalDirs {X : Set E} {v e : E} :
    e ∈ Convex.vertexEdgeDirs X v ↔ ∃ δ ∈ extremalDirs X v, e = ‖δ‖⁻¹ • δ := by
  rw [Convex.mem_vertexEdgeDirs_iff]
  constructor
  · rintro ⟨v', hadj, rfl⟩
    obtain ⟨_, _, δ, hδ, rfl⟩ := areNeighbors_iff_areAdjacentVertices.mpr hadj
    refine ⟨δ, hδ, ?_⟩
    rw [add_sub_cancel_left]
  · rintro ⟨δ, ⟨x', hx', hx'ne, hedge, rfl⟩, rfl⟩
    have hv : v ∈ X.extremePoints ℝ := left_mem_extremePoints_of_isFace_segment hx'ne hedge.1
    have hadj : Convex.AreAdjacentVertices X v x' :=
      areNeighbors_iff_areAdjacentVertices.mp
        ⟨hv, hx', x' - v, ⟨x', hx', hx'ne, hedge, rfl⟩, by abel⟩
    exact ⟨x', hadj, rfl⟩

/-- Two points `x₁, x₂` are **`C`-strong neighbors** in `X` if they are neighbors in `X` and share
some cost vector `c ∈ C` for which both lie in `optimalSet X c`. -/
def AreCStrongNeighbors (X C : Set E) (x₁ x₂ : E) : Prop :=
  AreNeighbors X x₁ x₂ ∧ ∃ c ∈ C, x₁ ∈ optimalSet X c ∧ x₂ ∈ optimalSet X c

/-- Definitional unfolding of `AreCStrongNeighbors`. -/
theorem areCStrongNeighbors_def (X C : Set E) (x₁ x₂ : E) :
    AreCStrongNeighbors X C x₁ x₂ =
      (AreNeighbors X x₁ x₂ ∧ ∃ c ∈ C, x₁ ∈ optimalSet X c ∧ x₂ ∈ optimalSet X c) := rfl

/-- `AreCStrongNeighbors X C` is symmetric. -/
theorem areCStrongNeighbors_symm {X C : Set E} {x₁ x₂ : E} (h : AreCStrongNeighbors X C x₁ x₂) :
    AreCStrongNeighbors X C x₂ x₁ :=
  ⟨areNeighbors_symm h.1, let ⟨c, hc, hx₁, hx₂⟩ := h.2; ⟨c, hc, hx₂, hx₁⟩⟩

/-- Every `C`-strong neighbor difference `x₂ - x₁` belongs to `relevantExtremalDirs X C`. -/
theorem sub_mem_relevantExtremalDirs_of_areCStrongNeighbors {X C : Set E} {x₁ x₂ : E}
    (h : AreCStrongNeighbors X C x₁ x₂) : x₂ - x₁ ∈ relevantExtremalDirs X C := by
  obtain ⟨⟨hx₁, _, δ, hδ, rfl⟩, c, hcC, hx₁_opt, hx₂_opt⟩ := h
  have hzero : ⟪c, δ⟫_ℝ = 0 := by
    have h1 := hx₁_opt.2 (x₁ + δ) hx₂_opt.1
    have h2 := hx₂_opt.2 x₁ hx₁_opt.1
    have heq : ⟪c, x₁ + δ⟫_ℝ = ⟪c, x₁⟫_ℝ := le_antisymm h2 h1
    rw [inner_add_right] at heq
    linarith
  refine ⟨x₁, hx₁, ?_, c, ⟨hx₁_opt, ?_⟩, hcC⟩
  · simpa [add_sub_cancel_left] using hδ
  · simpa [add_sub_cancel_left] using hzero

/-- Two points `x, x' ∈ Y` are **connected by neighboring extreme points in `Y`** if there exists a
finite sequence `x₀, ..., x_k` in `Y` starting at `x`, ending at `x'`, with consecutive elements
neighbors in `X`. -/
def ConnectedByNeighbors (X Y : Set E) (x x' : E) : Prop :=
  ∃ (h : ℕ) (seq : Fin (h + 1) → E),
    (∀ i, seq i ∈ Y) ∧ seq 0 = x ∧ seq ⟨h, Nat.lt_succ_self h⟩ = x' ∧
      ∀ i : Fin h, AreNeighbors X (seq i.castSucc) (seq i.succ)

/-- Definitional unfolding of `ConnectedByNeighbors`. -/
theorem connectedByNeighbors_def (X Y : Set E) (x x' : E) :
    ConnectedByNeighbors X Y x x' =
      (∃ (h : ℕ) (seq : Fin (h + 1) → E),
        (∀ i, seq i ∈ Y) ∧ seq 0 = x ∧ seq ⟨h, Nat.lt_succ_self h⟩ = x' ∧
          ∀ i : Fin h, AreNeighbors X (seq i.castSucc) (seq i.succ)) := rfl

/-- Characterization of `ConnectedByNeighbors`. -/
theorem connectedByNeighbors_iff {X Y : Set E} {x x' : E} :
    ConnectedByNeighbors X Y x x' ↔
      ∃ (h : ℕ) (seq : Fin (h + 1) → E),
        (∀ i, seq i ∈ Y) ∧ seq 0 = x ∧ seq ⟨h, Nat.lt_succ_self h⟩ = x' ∧
          ∀ i : Fin h, AreNeighbors X (seq i.castSucc) (seq i.succ) := Iff.rfl

/-- Two points `x, x' ∈ Y` are **`C`-strongly connected in `Y`** if they are joined by a finite
chain in `Y` of `C`-strong neighbors in `X`. -/
def StronglyConnectedIn (X C Y : Set E) (x x' : E) : Prop :=
  ∃ (h : ℕ) (seq : Fin (h + 1) → E),
    (∀ i, seq i ∈ Y) ∧ seq 0 = x ∧ seq ⟨h, Nat.lt_succ_self h⟩ = x' ∧
      ∀ i : Fin h, AreCStrongNeighbors X C (seq i.castSucc) (seq i.succ)

/-- Definitional unfolding of `StronglyConnectedIn`. -/
theorem stronglyConnectedIn_def (X C Y : Set E) (x x' : E) :
    StronglyConnectedIn X C Y x x' =
      (∃ (h : ℕ) (seq : Fin (h + 1) → E),
        (∀ i, seq i ∈ Y) ∧ seq 0 = x ∧ seq ⟨h, Nat.lt_succ_self h⟩ = x' ∧
          ∀ i : Fin h, AreCStrongNeighbors X C (seq i.castSucc) (seq i.succ)) := rfl

/-- Characterization of `StronglyConnectedIn`. -/
theorem stronglyConnectedIn_iff {X C Y : Set E} {x x' : E} :
    StronglyConnectedIn X C Y x x' ↔
      ∃ (h : ℕ) (seq : Fin (h + 1) → E),
        (∀ i, seq i ∈ Y) ∧ seq 0 = x ∧ seq ⟨h, Nat.lt_succ_self h⟩ = x' ∧
          ∀ i : Fin h, AreCStrongNeighbors X C (seq i.castSucc) (seq i.succ) := Iff.rfl

/-- A subset `Y ⊆ X.extremePoints ℝ` is connected by neighboring extreme points in `X`. -/
def IsConnectedExtremeSet (X Y : Set E) : Prop :=
  Y ⊆ X.extremePoints ℝ ∧ ∀ x ∈ Y, ∀ x' ∈ Y, ConnectedByNeighbors X Y x x'

/-- Definitional unfolding of `IsConnectedExtremeSet`. -/
theorem isConnectedExtremeSet_def (X Y : Set E) :
    IsConnectedExtremeSet X Y =
      (Y ⊆ X.extremePoints ℝ ∧ ∀ x ∈ Y, ∀ x' ∈ Y, ConnectedByNeighbors X Y x x') := rfl

/-- Characterization of `IsConnectedExtremeSet`. -/
theorem isConnectedExtremeSet_iff {X Y : Set E} :
    IsConnectedExtremeSet X Y ↔
      Y ⊆ X.extremePoints ℝ ∧ ∀ x ∈ Y, ∀ x' ∈ Y, ConnectedByNeighbors X Y x x' := Iff.rfl

/-- A subset `Y ⊆ X.extremePoints ℝ` is `C`-strongly connected by neighboring extreme points in `X`.
-/
def IsCStronglyConnectedSet (X C Y : Set E) : Prop :=
  Y ⊆ X.extremePoints ℝ ∧ ∀ x ∈ Y, ∀ x' ∈ Y, StronglyConnectedIn X C Y x x'

/-- Definitional unfolding of `IsCStronglyConnectedSet`. -/
theorem isCStronglyConnectedSet_def (X C Y : Set E) :
    IsCStronglyConnectedSet X C Y =
      (Y ⊆ X.extremePoints ℝ ∧ ∀ x ∈ Y, ∀ x' ∈ Y, StronglyConnectedIn X C Y x x') := rfl

/-- Characterization of `IsCStronglyConnectedSet`. -/
theorem isCStronglyConnectedSet_iff {X C Y : Set E} :
    IsCStronglyConnectedSet X C Y ↔
      Y ⊆ X.extremePoints ℝ ∧ ∀ x ∈ Y, ∀ x' ∈ Y, StronglyConnectedIn X C Y x x' := Iff.rfl

/-- Reflexivity of `ConnectedByNeighbors X Y` on `Y`. -/
theorem connectedByNeighbors_refl {X Y : Set E} {x : E} (hx : x ∈ Y) :
    ConnectedByNeighbors X Y x x :=
  ⟨0, fun _ ↦ x, fun _ ↦ hx, rfl, rfl, fun i ↦ Fin.elim0 i⟩

/-- Prepending a neighbor step `AreNeighbors X x y` (with `x ∈ Y`) to a neighbor chain
`ConnectedByNeighbors X Y y z`. -/
theorem connectedByNeighbors_cons {X Y : Set E} {x y z : E} (hx : x ∈ Y)
    (hxy : AreNeighbors X x y) (hyz : ConnectedByNeighbors X Y y z) :
    ConnectedByNeighbors X Y x z := by
  obtain ⟨h, seq, hY, h0, hl, hadj⟩ := hyz
  refine ⟨h + 1, (Fin.cons x seq : Fin (h + 2) → E), fun i ↦ Fin.cases hx hY i, rfl, ?_,
    fun i ↦ ?_⟩
  · change (Fin.cons x seq : Fin (h + 2) → E) (Fin.succ ⟨h, Nat.lt_succ_self h⟩) = z
    rw [Fin.cons_succ]
    exact hl
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · change AreNeighbors X ((Fin.cons x seq : Fin (h + 2) → E) 0)
        ((Fin.cons x seq : Fin (h + 2) → E) (Fin.succ 0))
      rw [Fin.cons_zero, Fin.cons_succ, h0]
      exact hxy
    · change AreNeighbors X ((Fin.cons x seq : Fin (h + 2) → E) j.castSucc.succ)
        ((Fin.cons x seq : Fin (h + 2) → E) j.succ.succ)
      rw [Fin.cons_succ, Fin.cons_succ]
      exact hadj j

/-- Reflexivity of `StronglyConnectedIn X C Y` on `Y`. -/
theorem stronglyConnectedIn_refl {X C Y : Set E} {x : E} (hx : x ∈ Y) :
    StronglyConnectedIn X C Y x x :=
  ⟨0, fun _ ↦ x, fun _ ↦ hx, rfl, rfl, fun i ↦ Fin.elim0 i⟩

/-- Prepending a `C`-strong neighbor step `AreCStrongNeighbors X C x y` (with `x ∈ Y`) to a
`C`-strong neighbor chain `StronglyConnectedIn X C Y y z`. -/
theorem stronglyConnectedIn_cons {X C Y : Set E} {x y z : E} (hx : x ∈ Y)
    (hxy : AreCStrongNeighbors X C x y) (hyz : StronglyConnectedIn X C Y y z) :
    StronglyConnectedIn X C Y x z := by
  obtain ⟨h, seq, hY, h0, hl, hadj⟩ := hyz
  refine ⟨h + 1, (Fin.cons x seq : Fin (h + 2) → E), fun i ↦ Fin.cases hx hY i, rfl, ?_,
    fun i ↦ ?_⟩
  · change (Fin.cons x seq : Fin (h + 2) → E) (Fin.succ ⟨h, Nat.lt_succ_self h⟩) = z
    rw [Fin.cons_succ]
    exact hl
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · change AreCStrongNeighbors X C ((Fin.cons x seq : Fin (h + 2) → E) 0)
        ((Fin.cons x seq : Fin (h + 2) → E) (Fin.succ 0))
      rw [Fin.cons_zero, Fin.cons_succ, h0]
      exact hxy
    · change AreCStrongNeighbors X C ((Fin.cons x seq : Fin (h + 2) → E) j.castSucc.succ)
        ((Fin.cons x seq : Fin (h + 2) → E) j.succ.succ)
      rw [Fin.cons_succ, Fin.cons_succ]
      exact hadj j

/-- Symmetry of `StronglyConnectedIn X C Y`. -/
theorem stronglyConnectedIn_symm {X C Y : Set E} {x y : E}
    (hxy : StronglyConnectedIn X C Y x y) : StronglyConnectedIn X C Y y x := by
  obtain ⟨h, seq, hY, h0, hl, hadj⟩ := hxy
  refine ⟨h, fun i ↦ seq i.rev, fun i ↦ hY i.rev, ?_, ?_, fun i ↦ ?_⟩
  · change seq (0 : Fin (h + 1)).rev = y
    rw [Fin.rev_zero]
    exact hl
  · change seq (Fin.last h).rev = x
    rw [Fin.rev_last]
    exact h0
  · dsimp only
    have h1 : (i.castSucc.rev : Fin (h + 1)) = i.rev.succ :=
      Fin.ext (by simp [Fin.rev]; omega)
    have h2 : (i.succ.rev : Fin (h + 1)) = i.rev.castSucc :=
      Fin.ext (by simp [Fin.rev])
    rw [h1, h2]
    exact areCStrongNeighbors_symm (hadj i.rev)

/-- Transitivity of `StronglyConnectedIn X C Y`. -/
theorem stronglyConnectedIn_trans {X C Y : Set E} {x y z : E}
    (hxy : StronglyConnectedIn X C Y x y) (hyz : StronglyConnectedIn X C Y y z) :
    StronglyConnectedIn X C Y x z := by
  obtain ⟨h, seq, hY, h0, hl, hadj⟩ := hxy
  have haux : ∀ (m : ℕ) (x₀ : E) (s : Fin (m + 1) → E),
      (∀ i, s i ∈ Y) → s 0 = x₀ → s ⟨m, Nat.lt_succ_self m⟩ = y →
      (∀ i : Fin m, AreCStrongNeighbors X C (s i.castSucc) (s i.succ)) →
      StronglyConnectedIn X C Y x₀ z := by
    intro m
    induction m with
    | zero =>
      intro x₀ s _ hs0 hsl _
      have hxy_eq : x₀ = y := by simpa [← hs0] using hsl
      rwa [hxy_eq]
    | succ k ih =>
      intro x₀ s hsY hs0 hsl hsadj
      have hrest := ih (s 1) (fun i ↦ s i.succ) (fun i ↦ hsY i.succ) rfl
        ((congrArg s (Fin.ext rfl)).trans hsl) (fun i ↦ hsadj i.succ)
      have hfirst : AreCStrongNeighbors X C x₀ (s 1) := by
        have h0step := hsadj 0
        simpa [hs0] using h0step
      exact stronglyConnectedIn_cons (hs0 ▸ hsY 0) hfirst hrest
  exact haux h x seq hY h0 hl hadj

private lemma stronglyConnectedIn_mono {X C Y₁ Y₂ : Set E} (hsub : Y₁ ⊆ Y₂) {x y : E}
    (h : StronglyConnectedIn X C Y₁ x y) : StronglyConnectedIn X C Y₂ x y := by
  obtain ⟨k, seq, hY, h0, hl, hadj⟩ := h
  exact ⟨k, seq, fun i ↦ hsub (hY i), h0, hl, hadj⟩

end ConnectivityDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every pair of extreme points of a convex polytope `P` is joined by an edge path inside
`P.extremePoints ℝ` (1-skeleton connectivity via simplex-pivot descent). -/
theorem isConnectedExtremeSet_of_isPolytope {P : Set E} (hP : Convex.IsPolytope P) :
    IsConnectedExtremeSet P (P.extremePoints ℝ) := by
  classical
  refine ⟨Subset.rfl, fun u hu v hv ↦ ?_⟩
  obtain ⟨c, hc_opt, -⟩ := exists_unique_argmin hP hv
  let below : E → Finset E := fun w ↦
    hP.extremePoints_finite.toFinset.filter (fun y ↦ ⟪c, y⟫_ℝ < ⟪c, w⟫_ℝ)
  have hwalk : ∀ n : ℕ, ∀ w ∈ P.extremePoints ℝ, (below w).card = n →
      ConnectedByNeighbors P (P.extremePoints ℝ) w v := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hw hn
      by_cases hwv : w = v
      · subst hwv; exact connectedByNeighbors_refl hw
      · have hv_opt : v ∈ optimalSet P c := hc_opt ▸ mem_singleton v
        have hw_nopt : w ∉ optimalSet P c := by rwa [hc_opt, mem_singleton_iff]
        have hlt_cvw : ⟪c, v⟫_ℝ < ⟪c, w⟫_ℝ := lt_of_le_of_ne
          (hv_opt.2 w (extremePoints_subset hw)) fun heq ↦ hw_nopt
            ⟨extremePoints_subset hw, fun y hy ↦ heq ▸ hv_opt.2 y hy⟩
        have hfd : v - w ∈ feasibleDirs P w := sub_mem_feasibleDirs (extremePoints_subset hv)
        obtain ⟨s, coeff, hs_ext, hcoeff_nn, hsum⟩ :=
          (mem_feasibleDirs_iff_exists_sum_extremalDirs hP hw).mp hfd
        have hsum_neg : ∑ δ ∈ s, coeff δ * ⟪c, δ⟫_ℝ < 0 := by
          have h1 : ⟪c, v - w⟫_ℝ = ∑ δ ∈ s, coeff δ * ⟪c, δ⟫_ℝ := by
            rw [hsum, inner_sum]
            exact Finset.sum_congr rfl fun δ _ ↦ by rw [real_inner_smul_right]
          rw [← h1, inner_sub_right]
          linarith
        have hex_neg : ∃ δ ∈ s, ⟪c, δ⟫_ℝ < 0 := by
          by_contra hall
          push Not at hall
          have hnn : 0 ≤ ∑ δ ∈ s, coeff δ * ⟪c, δ⟫_ℝ :=
            Finset.sum_nonneg fun δ hδ ↦ mul_nonneg (hcoeff_nn δ hδ) (hall δ hδ)
          linarith
        obtain ⟨δ, hδs, hδ_neg⟩ := hex_neg
        have hδ_ext : δ ∈ extremalDirs P w := hs_ext hδs
        let w' : E := w + δ
        have hw'_ext : w' ∈ P.extremePoints ℝ :=
          point_add_mem_extremePoints_of_mem_extremalDirs hδ_ext
        have hnbr : AreNeighbors P w w' := ⟨hw, hw'_ext, δ, hδ_ext, rfl⟩
        have hlt_ww' : ⟪c, w'⟫_ℝ < ⟪c, w⟫_ℝ := by
          dsimp [w']; rw [inner_add_right]; linarith
        have hsub : below w' ⊂ below w := by
          rw [Finset.ssubset_iff_of_subset fun y hy ↦ by
            simp only [below, Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, hy.2.trans hlt_ww'⟩]
          refine ⟨w', ?_, ?_⟩
          · simp only [below, Finset.mem_filter, hP.extremePoints_finite.mem_toFinset]
            exact ⟨hw'_ext, hlt_ww'⟩
          · simp [below]
        have hcard_lt : (below w').card < n := hn ▸ Finset.card_lt_card hsub
        exact connectedByNeighbors_cons hw hnbr (ih (below w').card hcard_lt w' hw'_ext rfl)
  exact hwalk (below u).card u hu rfl

/-- If `F` is a face of a polytope `X` (`Convex.IsFace X F`), every edge neighbor pair in `F` is
also a neighbor pair in `X`. -/
theorem areNeighbors_of_isFace {X F : Set E} (hX : Convex.IsPolytope X) (hF : Convex.IsFace X F)
    {x₁ x₂ : E} (h : AreNeighbors F x₁ x₂) : AreNeighbors X x₁ x₂ := by
  rw [areNeighbors_iff_isEdge] at h ⊢
  have hx₁ : x₁ ∈ X.extremePoints ℝ := (hF.extremePoints_eq ▸ h.1).1
  have hx₂ : x₂ ∈ X.extremePoints ℝ := (hF.extremePoints_eq ▸ h.2.1).1
  exact ⟨hx₁, hx₂, h.2.2.1, hF.trans hX h.2.2.2.1, h.2.2.2.2⟩

/-- **`C`-strong connectivity of optimal extreme points**:
for any `c ∈ C`, the extreme points of `X` minimizing `c` are `C`-strongly connected by
neighboring extreme points in `X`. -/
theorem optimalSet_extremePoints_cStronglyConnected {X C : Set E} (hX : Convex.IsPolytope X)
    {c : E} (hcC : c ∈ C) :
    IsCStronglyConnectedSet X C (X.extremePoints ℝ ∩ optimalSet X c) := by
  refine ⟨inter_subset_left, fun u hu v hv ↦ ?_⟩
  have hF : Convex.IsFace X (optimalSet X c) := optimalSet_isFace X c
  have hF_ext : (optimalSet X c).extremePoints ℝ = X.extremePoints ℝ ∩ optimalSet X c :=
    hF.extremePoints_eq
  obtain ⟨h, seq, hseq_mem, h0, hl, hadj⟩ :=
    (isConnectedExtremeSet_of_isPolytope (optimalSet_isPolytope hX c)).2 u
      (hF_ext ▸ hu) v (hF_ext ▸ hv)
  refine ⟨h, seq, fun i ↦ hF_ext ▸ hseq_mem i, h0, hl, fun i ↦ ?_⟩
  refine ⟨areNeighbors_of_isFace hX hF (hadj i), c, hcC, ?_, ?_⟩
  · exact (hF_ext ▸ hseq_mem i.castSucc).2
  · exact (hF_ext ▸ hseq_mem i.succ).2

/-- **`C`-strong connectivity of reachable extreme points**: when `C` is convex, the extreme
points in
`reachableSols X C` are `C`-strongly connected by neighboring extreme points in `X`. -/
theorem reachableSols_cStronglyConnected {X C : Set E} (hX : Convex.IsPolytope X)
    (hC : Convex ℝ C) :
    IsCStronglyConnectedSet X C (reachableSols X C ∩ X.extremePoints ℝ) := by
  refine ⟨inter_subset_right, fun x hx x' hx' ↦ ?_⟩
  obtain ⟨c, hcC, hx_opt⟩ := mem_reachableSols_iff.mp hx.1
  obtain ⟨c', hc'C, hx'_opt⟩ := mem_reachableSols_iff.mp hx'.1
  by_contra hnot
  let c_ : ℝ → E := fun α ↦ (1 - α) • c + α • c'
  have hc_cont : Continuous c_ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hc_mem : ∀ α ∈ Set.Icc (0 : ℝ) 1, c_ α ∈ C := fun α hα ↦
    hC hcC hc'C (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)
  let Y : Set E := reachableSols X C ∩ X.extremePoints ℝ
  let K : Set E := {y ∈ Y | StronglyConnectedIn X C Y x y}
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ ⋃ y ∈ K, c_ ⁻¹' optCone X y
  have hK_fin : K.Finite := hX.extremePoints_finite.subset fun _ hy ↦ hy.1.2
  have hS_cpt : IsCompact S := by
    refine isCompact_Icc.inter_right ?_
    exact hK_fin.isClosed_biUnion fun y _ ↦ (isClosed_optCone X y).preimage hc_cont
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, Set.mem_iUnion₂.mpr ⟨x, ⟨hx, stronglyConnectedIn_refl hx⟩, ?_⟩⟩
    simpa [c_] using hx_opt
  obtain ⟨αStar, hαStarS, hαStar_max⟩ := hS_cpt.exists_isGreatest ⟨0, h0S⟩
  have hα_Icc : αStar ∈ Set.Icc (0 : ℝ) 1 := hαStarS.1
  obtain ⟨y₀, hy₀K, hy₀_opt⟩ := Set.mem_iUnion₂.mp hαStarS.2
  by_cases hα1 : αStar = 1
  · have hy₀_opt' : y₀ ∈ optimalSet X c' := by simpa [c_, hα1] using hy₀_opt
    have hy₀_sub : X.extremePoints ℝ ∩ optimalSet X c' ⊆ Y := fun z hz ↦
      ⟨mem_reachableSols_iff.mpr ⟨c', hc'C, hz.2⟩, hz.1⟩
    have hconn := (optimalSet_extremePoints_cStronglyConnected hX hc'C).2 y₀
      ⟨hy₀K.1.2, hy₀_opt'⟩ x' ⟨hx'.2, hx'_opt⟩
    exact hnot (stronglyConnectedIn_trans hy₀K.2 (stronglyConnectedIn_mono hy₀_sub hconn))
  · have hα_lt : αStar < 1 := lt_of_le_of_ne hα_Icc.2 hα1
    obtain ⟨ε₀, hε₀_pos, hpseudo⟩ := pseudo_continuity_argmin hX (c_ αStar)
    let ε : ℝ := min ((1 - αStar) / 2) (ε₀ / (2 * (‖c' - c‖ + 1)))
    have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr hα_lt)) (by positivity)
    have hε_le1 : ε ≤ (1 - αStar) / 2 := min_le_left _ _
    have hα'_Icc : αStar + ε ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨add_nonneg hα_Icc.1 hε_pos.le, by linarith⟩
    have hdist : ‖c_ αStar - c_ (αStar + ε)‖ < ε₀ := by
      have hdiff : c_ αStar - c_ (αStar + ε) = -(ε • (c' - c)) := by
        dsimp [c_]
        module
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
      have hle : ε ≤ ε₀ / (2 * (‖c' - c‖ + 1)) := min_le_right _ _
      calc ε * ‖c' - c‖ ≤ (ε₀ / (2 * (‖c' - c‖ + 1))) * ‖c' - c‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ < ε₀ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg (c' - c)]
    have hopt_sub : optimalSet X (c_ (αStar + ε)) ⊆ optimalSet X (c_ αStar) :=
      hpseudo (c_ (αStar + ε)) hdist
    have hXne : X.Nonempty := ⟨x, extremePoints_subset hx.2⟩
    have hopt_ne : (optimalSet X (c_ (αStar + ε))).Nonempty :=
      optimalSet_nonempty hX.isCompact hXne (c_ (αStar + ε))
    have hopt_ext_ne : (X.extremePoints ℝ ∩ optimalSet X (c_ (αStar + ε))).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hconv := optimalSet_eq_convexHull_extremePoints hX (c_ (αStar + ε))
      rw [hempty, convexHull_empty] at hconv
      rw [hconv] at hopt_ne
      exact hopt_ne.ne_empty rfl
    obtain ⟨z, hz_ext, hz_opt⟩ := hopt_ext_ne
    have hz_optα : z ∈ optimalSet X (c_ αStar) := hopt_sub hz_opt
    have hcα_C : c_ αStar ∈ C := hc_mem αStar hα_Icc
    have hcα'_C : c_ (αStar + ε) ∈ C := hc_mem (αStar + ε) hα'_Icc
    have hy₀_sub : X.extremePoints ℝ ∩ optimalSet X (c_ αStar) ⊆ Y := fun w hw ↦
      ⟨mem_reachableSols_iff.mpr ⟨c_ αStar, hcα_C, hw.2⟩, hw.1⟩
    have hconn := (optimalSet_extremePoints_cStronglyConnected hX hcα_C).2 y₀
      ⟨hy₀K.1.2, hy₀_opt⟩ z ⟨hz_ext, hz_optα⟩
    have hzK : z ∈ K :=
      ⟨⟨mem_reachableSols_iff.mpr ⟨c_ (αStar + ε), hcα'_C, hz_opt⟩, hz_ext⟩,
        stronglyConnectedIn_trans hy₀K.2 (stronglyConnectedIn_mono hy₀_sub hconn)⟩
    have hmemS : αStar + ε ∈ S := ⟨hα'_Icc, Set.mem_iUnion₂.mpr ⟨z, hzK, hz_opt⟩⟩
    have hle := hαStar_max hmemS
    linarith

end Connectivity

/-! ### 3. Span theorem, dual-polytope characterization, and MIP corollary (Section 3.3) -/

section TheoremTwoAndThree

section RelDirEq
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ray-endpoint justification for relevant extreme directions: for any
`δ ∈ extremalDirs X xStar` and `c ∈ optConeFace X xStar δ`, `xStar + δ` is an extreme point of
`X` optimal for `c`, hence a `C`-strong neighbor of `xStar` when `c ∈ C`. -/
theorem mem_optConeFace_add_extremalDir {X C : Set E} {xStar δ c : E}
    (hxStar : xStar ∈ X.extremePoints ℝ) (hδ : δ ∈ extremalDirs X xStar)
    (hc : c ∈ optConeFace X xStar δ ∩ C) :
    AreCStrongNeighbors X C xStar (xStar + δ) ∧
      xStar ∈ reachableSols X C ∩ X.extremePoints ℝ ∧
      xStar + δ ∈ reachableSols X C ∩ X.extremePoints ℝ := by
  have hx'_ext : xStar + δ ∈ X.extremePoints ℝ := point_add_mem_extremePoints_of_mem_extremalDirs hδ
  have hxStar_opt : xStar ∈ optimalSet X c := hc.1.1
  have hx'_opt : xStar + δ ∈ optimalSet X c := by
    refine ⟨extremePoints_subset hx'_ext, fun y hy ↦ ?_⟩
    have h0 : ⟪c, δ⟫_ℝ = 0 := hc.1.2
    rw [inner_add_right, h0, add_zero]
    exact hxStar_opt.2 y hy
  exact ⟨⟨⟨hxStar, hx'_ext, δ, hδ, rfl⟩, c, hc.2, hxStar_opt, hx'_opt⟩,
    ⟨mem_reachableSols_iff.mpr ⟨c, hc.2, hxStar_opt⟩, hxStar⟩,
    ⟨mem_reachableSols_iff.mpr ⟨c, hc.2, hx'_opt⟩, hx'_ext⟩⟩

/-- Characterization of `relevantExtremalDirs X C` as differences `x₂ - x₁` between pairs of
`C`-strong neighbor extreme points `x₁, x₂ ∈ reachableSols X C ∩ X.extremePoints ℝ`. -/
theorem relevantExtremalDirs_eq_cStrongNeighbor_diffs (X C : Set E) :
    relevantExtremalDirs X C =
      {δ | ∃ x₁ ∈ reachableSols X C ∩ X.extremePoints ℝ,
        ∃ x₂ ∈ reachableSols X C ∩ X.extremePoints ℝ,
        AreCStrongNeighbors X C x₁ x₂ ∧ δ = x₂ - x₁} := by
  ext δ
  constructor
  · rintro ⟨xStar, hxStar, hδ, c, hc⟩
    obtain ⟨hnbr, hxStar_mem, hx'_mem⟩ := mem_optConeFace_add_extremalDir hxStar hδ hc
    exact ⟨xStar, hxStar_mem, xStar + δ, hx'_mem, hnbr, (add_sub_cancel_left xStar δ).symm⟩
  · rintro ⟨x₁, -, x₂, -, hnbr, rfl⟩
    exact sub_mem_relevantExtremalDirs_of_areCStrongNeighbors hnbr

end RelDirEq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma vectorSpan_convexHull_eq (S : Set E) :
    vectorSpan ℝ (convexHull ℝ S) = vectorSpan ℝ S := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

/-- **Span equality for relevant extreme directions**: for a
convex polytope `X` and a convex uncertainty set `C`, the span of the relevant extreme directions
equals `vectorSpan ℝ (reachableSols X C)`. -/
theorem span_relevantExtremalDirs_eq_vectorSpan_reachableSols
    {X C : Set E} (hX : Convex.IsPolytope X) (hC : Convex ℝ C) :
    Submodule.span ℝ (relevantExtremalDirs X C) = vectorSpan ℝ (reachableSols X C) := by
  let Y : Set E := reachableSols X C ∩ X.extremePoints ℝ
  let S₁ : Set E :=
    {d | ∃ x₁ ∈ Y, ∃ x₂ ∈ Y, AreCStrongNeighbors X C x₁ x₂ ∧ d = x₂ - x₁}
  have h1 : Submodule.span ℝ (relevantExtremalDirs X C) = Submodule.span ℝ S₁ := by
    rw [relevantExtremalDirs_eq_cStrongNeighbor_diffs]
  have h2 : Submodule.span ℝ S₁ = Submodule.span ℝ {d | ∃ x₁ ∈ Y, ∃ x₂ ∈ Y, d = x₁ - x₂} := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x₁, hx₁, x₂, hx₂, _, rfl⟩
      exact ⟨x₂, hx₂, x₁, hx₁, rfl⟩
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      obtain ⟨h, seq, hY, h0, hl, hadj⟩ := (reachableSols_cStronglyConnected hX hC).2 x' hx' x hx
      have htele : ∀ (m : ℕ) (f : Fin (m + 1) → E),
          ∑ i : Fin m, (f i.succ - f i.castSucc) = f ⟨m, Nat.lt_succ_self m⟩ - f 0 := by
        intro m
        induction m with
        | zero => intro f; simp
        | succ k ih =>
          intro f
          rw [Fin.sum_univ_succ]
          have h1 := ih (fun i ↦ f i.succ)
          have hlast : f (Fin.succ ⟨k, Nat.lt_succ_self k⟩) =
              f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := congrArg f (Fin.ext rfl)
          have hsum_eq : ∑ i : Fin k, (f i.succ.succ - f i.succ.castSucc) =
              ∑ i : Fin k, (f i.succ.succ - f i.castSucc.succ) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl]
          rw [hsum_eq, h1, hlast]
          change (f (Fin.succ 0) - f 0) +
              (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ - f (Fin.succ 0)) =
            f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ - f 0
          abel
      have hsum : ∑ i : Fin h, (seq i.succ - seq i.castSucc) = x - x' := by
        rw [htele h seq, hl, h0]
      rw [← hsum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span
        ⟨seq i.castSucc, hY i.castSucc, seq i.succ, hY i.succ, hadj i, rfl⟩
  have h3 : Submodule.span ℝ {d | ∃ x₁ ∈ Y, ∃ x₂ ∈ Y, d = x₁ - x₂} = vectorSpan ℝ Y := by
    rw [vectorSpan_def]
    congr 1
    ext d
    simp only [Set.mem_vsub, vsub_eq_sub, mem_ofPred_eq, eq_comm]
  have h4 : vectorSpan ℝ Y = vectorSpan ℝ (reachableSols X C) := by
    refine le_antisymm (vectorSpan_mono ℝ inter_subset_left) ?_
    have hsub : reachableSols X C ⊆ (convexHull ℝ Y : Set E) := by
      intro x hx
      obtain ⟨c, hcC, hx_opt⟩ := mem_reachableSols_iff.mp hx
      have hconv := optimalSet_eq_convexHull_extremePoints hX c
      rw [hconv] at hx_opt
      refine convexHull_mono (fun y hy ↦ ?_) hx_opt
      exact ⟨mem_reachableSols_iff.mpr ⟨c, hcC, hy.2⟩, hy.1⟩
    exact (vectorSpan_mono ℝ hsub).trans_eq (vectorSpan_convexHull_eq Y)
  rw [h1, h2, h3, h4]

/-- Full-space specialization (`C = Set.univ`): for a nonempty bounded standard-form polyhedron
`stdPolyhedron A b`, `vectorSpan ℝ (reachableSols (stdPolyhedron A b) Set.univ)` equals
`activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A` (which also equals
`vectorSpan ℝ (stdPolyhedron A b)`). -/
theorem vectorSpan_reachableSols_univ_stdPolyhedron {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} (hne : (stdPolyhedron A b).Nonempty)
    (hbdd : Bornology.IsBounded (stdPolyhedron A b)) :
    vectorSpan ℝ (reachableSols (stdPolyhedron A b) Set.univ) =
      activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A := by
  let X := stdPolyhedron A b
  have hpoly : Convex.IsPolytope X := isPolytope_of_stdPolyhedron hne hbdd
  refine le_antisymm ?_ ?_
  · exact (vectorSpan_mono ℝ (reachableSols_subset X Set.univ)).trans
      (vectorSpan_stdPolyhedron_le A b)
  · obtain ⟨xStar, hxStar_opt⟩ := optimalSet_nonempty (isCompact_stdPolyhedron hbdd) hne 0
    have hconv : optimalSet X 0 = convexHull ℝ (X.extremePoints ℝ ∩ optimalSet X 0) :=
      optimalSet_eq_convexHull_extremePoints hpoly 0
    have hex_ext : (X.extremePoints ℝ ∩ optimalSet X 0).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, convexHull_empty] at hconv
      rw [hconv] at hxStar_opt
      exact hxStar_opt
    obtain ⟨v, hv_ext, _⟩ := hex_ext
    rw [← span_relevantExtremalDirs_eq_vectorSpan_reachableSols hpoly convex_univ,
      ← extremalDirs_span_eq hbdd hv_ext]
    refine Submodule.span_mono fun δ hδ ↦ ?_
    exact ⟨v, hv_ext, hδ, 0, ⟨zero_mem_optCone (extremePoints_subset hv_ext), by simp⟩,
      Set.mem_univ _⟩

/-- **Reachable-solution sufficiency characterization (dataset version)**: for a convex polytope
`X` and a relatively open convex
uncertainty set `C`, a dataset `D` is sufficient iff
`vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D`. -/
theorem isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex
    {X C D : Set E} (hX : Convex.IsPolytope X) (hCopen : IsRelativelyOpen C)
    (hCconv : Convex ℝ C) :
    IsSufficientDataset X C D ↔
      vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D := by
  rw [isSufficientDataset_iff_span_relevantExtremalDirs_of_isRelativelyOpen_convex hX hCopen hCconv,
    span_relevantExtremalDirs_eq_vectorSpan_reachableSols hX hCconv]

/-- **Reachable-solution sufficiency characterization (pairwise difference version)**:
`IsSufficientDataset X C D` iff every pairwise difference of
reachable solutions lies in `(vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D`. -/
theorem isSufficientDataset_iff_reachableSols_of_isRelativelyOpen_convex
    {X C D : Set E} (hX : Convex.IsPolytope X) (hCopen : IsRelativelyOpen C)
    (hCconv : Convex ℝ C) :
    IsSufficientDataset X C D ↔
      (reachableSols X C -ᵥ reachableSols X C) ⊆
        (((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D : Submodule ℝ E) : Set E) := by
  rw [isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex hX hCopen hCconv,
    vectorSpan_def, Submodule.span_le]

/-- **Reachable-solution sufficiency characterization (tuple version)**: for a convex polytope
`X` and a relatively open convex
uncertainty set `C`, a tuple `q : Fin N → E` is sufficient iff
`vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q)`. -/
theorem isSufficientTuple_iff_reachableSols_of_isRelativelyOpen_convex
    {X C : Set E} (hX : Convex.IsPolytope X) (hCopen : IsRelativelyOpen C)
    (hCconv : Convex ℝ C) {N : ℕ} (q : Fin N → E) :
    IsSufficientTuple X C q ↔
      vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q) :=
  (isSufficientTuple_iff_isSufficientDataset_range q).trans
    (isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex hX hCopen hCconv)

/-- Binary lattice `{0, 1}^d` in `EuclideanSpace ℝ (Fin d)`. -/
def binaryCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i = 0 ∨ x i = 1}

/-- Membership characterization for `binaryCube`. -/
@[simp, grind =]
theorem mem_binaryCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ binaryCube d ↔ ∀ i : Fin d, x i = 0 ∨ x i = 1 := Iff.rfl

/-- `binaryCube d` is finite (cardinality `2^d`). -/
theorem binaryCube_finite (d : ℕ) : (binaryCube d).Finite := by
  let enc : EuclideanSpace ℝ (Fin d) → (Fin d → Bool) := fun x i ↦ decide (x i = 1)
  refine Set.Finite.of_finite_image (f := enc) (Set.toFinite _) fun x hx y hy hxy ↦ ?_
  ext i
  have hi := congrFun hxy i
  rcases hx i with hx0 | hx1 <;> rcases hy i with hy0 | hy1
  · rw [hx0, hy0]
  · simp [enc, hx0, hy1] at hi
  · simp [enc, hx1, hy0] at hi
  · rw [hx1, hy1]

omit [FiniteDimensional ℝ E] in
private lemma isPolytope_convexHull_of_finite {S : Set E} (hS : S.Finite) :
    Convex.IsPolytope (convexHull ℝ S) :=
  ⟨hS.toFinset, by simp⟩

omit [FiniteDimensional ℝ E] in
private lemma optimalSet_convexHull_extremePoints_subset {S : Set E} (hS : S.Finite) (c : E) :
    (convexHull ℝ S).extremePoints ℝ ∩ optimalSet (convexHull ℝ S) c ⊆ optimalSet S c := by
  rintro x ⟨hx_ext, hx_opt⟩
  rw [← hS.coe_toFinset] at hx_ext
  have hxS : x ∈ S := by
    simpa [hS.coe_toFinset] using (extremePoints_convexHull_subset (𝕜 := ℝ) hx_ext)
  exact ⟨hxS, fun y hy ↦ hx_opt.2 y (subset_convexHull ℝ S hy)⟩

omit [FiniteDimensional ℝ E] in
private lemma optimalSet_subset_optimalSet_convexHull {S : Set E} (c : E) :
    optimalSet S c ⊆ optimalSet (convexHull ℝ S) c := by
  rintro x ⟨hxS, hxmin⟩
  refine ⟨subset_convexHull ℝ S hxS, fun y hy ↦ ?_⟩
  have hconv : Convex ℝ {z : E | ⟪c, x⟫_ℝ ≤ ⟪c, z⟫_ℝ} :=
    (convex_Ici ⟪c, x⟫_ℝ).linear_preimage (innerSL ℝ c).toLinearMap
  exact convexHull_min (fun z hz ↦ hxmin z hz) hconv hy

/-- **Repaired binary MIP reachable-solution characterization**:
for a relatively open convex uncertainty set `C`, a dataset `D` is sufficient for binary
constrained optimization over `X ∩ binaryCube d` iff
`vectorSpan ℝ (reachableSols (X ∩ binaryCube d) C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D`. -/
theorem isSufficientDataset_binary_iff {d : ℕ}
    {X C D : Set (EuclideanSpace ℝ (Fin d))}
    (hCopen : IsRelativelyOpen C) (hCconv : Convex ℝ C) :
    IsSufficientDataset (X ∩ binaryCube d) C D ↔
      vectorSpan ℝ (reachableSols (X ∩ binaryCube d) C) ≤
        (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := X ∩ binaryCube d
  let P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ S
  have hSfin : S.Finite := (binaryCube_finite d).subset inter_subset_right
  have hP : Convex.IsPolytope P := isPolytope_convexHull_of_finite hSfin
  have hsuff_eq : IsSufficientDataset S C D ↔ IsSufficientDataset P C D := by
    simp only [isSufficientDataset_iff_proj]
    refine forall₂_congr fun c _ ↦ forall₂_congr fun c' _ ↦ imp_congr_right fun _ ↦ ?_
    constructor
    · intro heq
      rw [optimalSet_eq_convexHull_extremePoints hP c, optimalSet_eq_convexHull_extremePoints hP c']
      congr 1
      ext x
      refine ⟨fun ⟨hxext, hxopt⟩ ↦ ⟨hxext, ?_⟩, fun ⟨hxext, hxopt⟩ ↦ ⟨hxext, ?_⟩⟩
      · have hxS : x ∈ optimalSet S c :=
          optimalSet_convexHull_extremePoints_subset hSfin c ⟨hxext, hxopt⟩
        exact ⟨extremePoints_subset hxext,
          (optimalSet_subset_optimalSet_convexHull c' (heq ▸ hxS)).2⟩
      · have hxS : x ∈ optimalSet S c' :=
          optimalSet_convexHull_extremePoints_subset hSfin c' ⟨hxext, hxopt⟩
        exact ⟨extremePoints_subset hxext,
          (optimalSet_subset_optimalSet_convexHull c (heq.symm ▸ hxS)).2⟩
    · intro heq
      ext x
      constructor
      · intro hx
        exact ⟨hx.1, fun y hy ↦ (heq ▸ optimalSet_subset_optimalSet_convexHull c hx).2 y
          (subset_convexHull ℝ S hy)⟩
      · intro hx
        exact ⟨hx.1, fun y hy ↦ (heq.symm ▸ optimalSet_subset_optimalSet_convexHull c' hx).2 y
          (subset_convexHull ℝ S hy)⟩
  have hspan_eq : vectorSpan ℝ (reachableSols S C) = vectorSpan ℝ (reachableSols P C) := by
    refine le_antisymm (vectorSpan_mono ℝ fun x hx ↦ ?_) ?_
    · obtain ⟨c, hcC, hx_opt⟩ := mem_reachableSols_iff.mp hx
      exact mem_reachableSols_iff.mpr ⟨c, hcC, optimalSet_subset_optimalSet_convexHull c hx_opt⟩
    · have hsub : reachableSols P C ⊆ (convexHull ℝ (reachableSols S C) : Set _) := by
        intro x hx
        obtain ⟨c, hcC, hx_opt⟩ := mem_reachableSols_iff.mp hx
        rw [optimalSet_eq_convexHull_extremePoints hP c] at hx_opt
        refine convexHull_mono (fun y hy ↦ ?_) hx_opt
        exact mem_reachableSols_iff.mpr
          ⟨c, hcC, optimalSet_convexHull_extremePoints_subset hSfin c hy⟩
      exact (vectorSpan_mono ℝ hsub).trans_eq (vectorSpan_convexHull_eq _)
  rw [hsuff_eq, hspan_eq]
  exact isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex hP hCopen hCconv

/-- Tuple version of `isSufficientDataset_binary_iff`. -/
theorem isSufficientTuple_binary_iff {d N : ℕ}
    {X C : Set (EuclideanSpace ℝ (Fin d))}
    (hCopen : IsRelativelyOpen C) (hCconv : Convex ℝ C)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSufficientTuple (X ∩ binaryCube d) C q ↔
      vectorSpan ℝ (reachableSols (X ∩ binaryCube d) C) ≤
        (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q) :=
  (isSufficientTuple_iff_isSufficientDataset_range q).trans
    (isSufficientDataset_binary_iff hCopen hCconv)

end TheoremTwoAndThree

/-! ### 4. End-to-end sufficiency bridges for QuerySelection constructions -/

section QuerySelectionBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **End-to-end basis query sufficiency**: if `X` is
a convex polytope, `C` is convex, `B` is a basis of `E`, and `v` spans
`vectorSpan ℝ (reachableSols X C)`, then `basisQuerySet B v` is sufficient for `(X, C)`. -/
theorem basisQuerySet_isSufficient {X C : Set E} (hX : Convex.IsPolytope X) (hC : Convex ℝ C)
    {d k : ℕ} (B : Module.Basis (Fin d) ℝ E) (v : Fin k → E)
    (hspan : vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ (Set.range v)) :
    IsSufficientDataset X C (basisQuerySet B v : Set E) :=
  isSufficientDataset_of_relevantExtremalDirs_le_of_convex hX hC
    ((Submodule.span_le.mpr (relevantExtremalDirs_subset_vectorSpan_reachableSols X C)).trans
      ((basisQuerySet_covers B v hspan).trans le_sup_right))

/-- End-to-end optimality of `basisQuerySet B v` when `C` is open convex (`C = Set.univ` or
`IsOpen C` so `(vectorSpan ℝ C)ᗮ = ⊥`). -/
theorem basisQuerySet_minimal_of_isOpen {X C : Set E} (hX : Convex.IsPolytope X)
    (hCopen : IsOpen C) (hCconv : Convex ℝ C) (hCne : C.Nonempty)
    {d k : ℕ} (B : Module.Basis (Fin d) ℝ E) (v : Fin k → E)
    (hv : Set.range v ⊆ (vectorSpan ℝ (reachableSols X C) : Set E))
    {D : Finset E} (hDQ : (D : Set E) ⊆ Set.range B) (hD : IsSufficientDataset X C (D : Set E)) :
    (basisQuerySet B v).card ≤ D.card := by
  have hVtop : vectorSpan ℝ C = ⊤ := by
    obtain ⟨c₀, hc₀⟩ := hCne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hCopen c₀ hc₀
    have hdim : Module.finrank ℝ (vectorSpan ℝ C) = Module.finrank ℝ E := by
      refine le_antisymm (Submodule.finrank_le _) ?_
      have hsub : Metric.closedBall c₀ (r / 2) ⊆ C := fun y hy ↦ hball (by
        rw [Metric.mem_ball]; exact (Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hr))
      have hle := Convex.affineDim_mono hsub
      rw [Convex.affineDim_closedBall_eq_finrank c₀ (half_pos hr)] at hle
      exact hle
    exact Submodule.eq_top_of_finrank_eq hdim
  have hsuff := (isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex hX
    (isRelativelyOpen_of_isOpen hCopen) hCconv).mp hD
  rw [hVtop, Submodule.top_orthogonal_eq_bot, bot_sup_eq] at hsuff
  exact basisQuerySet_card_le_of_le_span B v hv hDQ hsuff

/-- **End-to-end extreme-point query sufficiency**: if `X` is a convex polytope, `C` is
convex, `x₀ ∈ reachableSols X C ∩ X.extremePoints ℝ`,
`(U : Set E) ⊆ reachableSols X C ∩ X.extremePoints ℝ`, and `(· - x₀) '' U` spans
`vectorSpan ℝ (reachableSols X C)`, then `extremePointsQuerySet C x₀ U` is a sufficient dataset
contained in `X.extremePoints ℝ` of cardinality `missingInfoSet X C + 1`. -/
theorem extremePointsQuerySet_isSufficient {X C : Set E} (hX : Convex.IsPolytope X)
    (hC : Convex ℝ C) {x₀ : E} {U : Finset E}
    (hx₀ : x₀ ∈ reachableSols X C ∩ X.extremePoints ℝ)
    (hU : (U : Set E) ⊆ reachableSols X C ∩ X.extremePoints ℝ)
    (hspan : vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ ((· - x₀) '' (U : Set E))) :
    (extremePointsQuerySet C x₀ U : Set E) ⊆ X.extremePoints ℝ ∧
      IsSufficientDataset X C (extremePointsQuerySet C x₀ U : Set E) ∧
      (extremePointsQuerySet C x₀ U).card = missingInfoSet X C + 1 :=
  ⟨extremePointsQuerySet_subset hx₀.2 (hU.trans inter_subset_right),
    isSufficientDataset_of_relevantExtremalDirs_le_of_convex hX hC
      ((Submodule.span_le.mpr (relevantExtremalDirs_subset_vectorSpan_reachableSols X C)).trans
        (extremePointsQuerySet_covers hspan)),
    extremePointsQuerySet_card_eq hx₀.1 (hU.trans inter_subset_left) hspan⟩

/-- **End-to-end vector-space query sufficiency and minimality**: when `Q` is a subspace covering
`vectorSpan ℝ (reachableSols X C)` modulo `(vectorSpan ℝ C)ᗮ`, `vecSpaceQuerySet` gives a
sufficient dataset of exact cardinality `missingInfoSet X C`, minimal when `C` is relatively
open. -/
theorem vecSpaceQuerySet_isSufficient {X C : Set E} (hX : Convex.IsPolytope X)
    (hCopen : IsRelativelyOpen C) (hCconv : Convex ℝ C) (Q : Submodule ℝ E)
    (hcov : vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Q) :
    let D := vecSpaceQuerySet (vectorSpan ℝ (reachableSols X C)) (vectorSpan ℝ C) Q hcov
    (D : Set E) ⊆ Q ∧ IsSufficientDataset X C (D : Set E) ∧ D.card = missingInfoSet X C ∧
      ∀ D' : Finset E, IsSufficientDataset X C (D' : Set E) → D.card ≤ D'.card := by
  refine ⟨vecSpaceQuerySet_subset _ _ _ hcov,
    (isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex hX hCopen hCconv).mpr
      (vecSpaceQuerySet_covers _ _ _ hcov),
    vecSpaceQuerySet_card_eq _ _ _ hcov, fun D' hD' ↦ ?_⟩
  exact vecSpaceQuerySet_card_minimal _ _ _ hcov
    ((isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex hX hCopen hCconv).mp
      hD')

/-- **End-to-end relatively open query sufficiency and minimality**: for a convex polytope `X`,
relatively open convex `C`, and nonempty relatively open `Q` covering
`vectorSpan ℝ (reachableSols X C)` modulo `(vectorSpan ℝ C)ᗮ`, `relOpenMinimalCover` yields a
minimal sufficient dataset in `Q` of cardinality at most `missingInfoSet X C + 1`. -/
theorem relOpenMinimalCover_isSufficient {X C Q : Set E} (hX : Convex.IsPolytope X)
    (hCopen : IsRelativelyOpen C) (hCconv : Convex ℝ C)
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty)
    (hcov : vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ Q) :
    let D := relOpenMinimalCover (vectorSpan ℝ (reachableSols X C)) (vectorSpan ℝ C) hQ hQne hcov
    (D : Set E) ⊆ Q ∧ IsSufficientDataset X C (D : Set E) ∧ D.card ≤ missingInfoSet X C + 1 ∧
      ∀ D' : Finset E, (D' : Set E) ⊆ Q → IsSufficientDataset X C (D' : Set E) → D.card ≤ D'.card :=
  ⟨relOpenMinimalCover_subset _ _ hQ hQne hcov,
    (isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex hX hCopen hCconv).mpr
      (relOpenMinimalCover_covers _ _ hQ hQne hcov),
    by
      rw [missingInfoSet_def]
      by_cases h0 : missingInfo (vectorSpan ℝ (reachableSols X C)) (vectorSpan ℝ C) = 0
      · rw [relOpenMinimalCover_card_eq_zero _ _ hQ hQne hcov h0]; omega
      · have hpos := Nat.pos_of_ne_zero h0
        by_cases hne : ((Q ∩ (((vectorSpan ℝ (reachableSols X C) ⊔ (vectorSpan ℝ C)ᗮ :
            Submodule ℝ E) : Set E))) \ ((vectorSpan ℝ C)ᗮ : Set E)).Nonempty
        · rw [relOpenMinimalCover_card_eq_of_nonempty _ _ hQ hQne hcov hpos hne]; omega
        · rw [relOpenMinimalCover_card_eq_add_one_of_empty _ _ hQ hQne hcov hpos hne],
    fun D' hD'Q hD' ↦ relOpenMinimalCover_card_le _ _ hQ hQne hcov hD'Q
      ((isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex hX hCopen hCconv).mp
        hD')⟩

/-- **Sufficient dataset size lower bound (dataset version)**: for a convex polytope `X` and a
relatively open
convex uncertainty set `C`, any finite sufficient dataset `D` has cardinality at least
`missingInfoSet X C`. -/
theorem missingInfoSet_le_card_of_isSufficientDataset {X C : Set E}
    (hX : Convex.IsPolytope X) (hCopen : IsRelativelyOpen C) (hCconv : Convex ℝ C)
    {D : Finset E} (hD : IsSufficientDataset X C (D : Set E)) :
    missingInfoSet X C ≤ D.card :=
  missingInfoSet_le_card X C
    ((isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex hX hCopen hCconv).mp hD)

/-- **Sufficient dataset size lower bound (tuple version)**: for a convex polytope `X` and a
relatively open
convex uncertainty set `C`, any sufficient finite query tuple `q : Fin N → E` has length
`N ≥ missingInfoSet X C`. -/
theorem missingInfoSet_le_of_isSufficientTuple {X C : Set E}
    (hX : Convex.IsPolytope X) (hCopen : IsRelativelyOpen C) (hCconv : Convex ℝ C)
    {N : ℕ} {q : Fin N → E} (hq : IsSufficientTuple X C q) :
    missingInfoSet X C ≤ N := by
  classical
  have hD : IsSufficientDataset X C ((Finset.univ.image q : Finset E) : Set E) := by
    simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      (isSufficientTuple_iff_isSufficientDataset_range q).mp hq
  exact (missingInfoSet_le_card_of_isSufficientDataset hX hCopen hCconv hD).trans
    (Finset.card_image_le.trans (by simp))

/-- **Convex query-set sufficiency (end-to-end)**: for a convex polytope `X`, convex `C`, and
nonempty convex `Q` with `vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ span ℝ Q`, there
exists a sufficient finite dataset `D ⊆ Q` of cardinality at most `missingInfoSet X C + 1`. -/
theorem convex_exists_isSufficient_card_le_add_one {X C Q : Set E}
    (hX : Convex.IsPolytope X) (hC : Convex ℝ C) (hQ : Convex ℝ Q) (hQne : Q.Nonempty)
    (hcov : vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ Q) :
    ∃ D : Finset E, (D : Set E) ⊆ Q ∧ IsSufficientDataset X C (D : Set E) ∧
      D.card ≤ missingInfoSet X C + 1 := by
  obtain ⟨D, hDQ, hDcov, hDcard⟩ := convex_query_covering_card_le_add_one _ _ hQ hQne hcov
  exact ⟨D, hDQ, isSufficientDataset_of_relevantExtremalDirs_le_of_convex hX hC
    ((Submodule.span_le.mpr (relevantExtremalDirs_subset_vectorSpan_reachableSols X C)).trans
      hDcov), hDcard⟩

/-- **Convex query-set sufficiency and near-optimality**: for a convex polytope `X`, a relatively
open convex uncertainty set `C`, and a nonempty convex query set `Q` covering
`vectorSpan ℝ (reachableSols X C)` modulo `(vectorSpan ℝ C)ᗮ`, there exists a finite sufficient
dataset `D ⊆ Q` of cardinality at most `missingInfoSet X C + 1`, hence exceeding the cardinality
of any sufficient finite dataset `D'` by at most `1`. -/
theorem convex_exists_isSufficientDataset_card_le_add_one {X C Q : Set E}
    (hX : Convex.IsPolytope X) (hCopen : IsRelativelyOpen C) (hCconv : Convex ℝ C)
    (hQ : Convex ℝ Q) (hQne : Q.Nonempty)
    (hcov : vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ Q) :
    ∃ D : Finset E, (D : Set E) ⊆ Q ∧ IsSufficientDataset X C (D : Set E) ∧
      D.card ≤ missingInfoSet X C + 1 ∧
      ∀ D' : Finset E, IsSufficientDataset X C (D' : Set E) → D.card ≤ D'.card + 1 := by
  obtain ⟨D, hDQ, hD, hDcard⟩ :=
    convex_exists_isSufficient_card_le_add_one hX hCconv hQ hQne hcov
  refine ⟨D, hDQ, hD, hDcard, fun D' hD' ↦ ?_⟩
  have hlow := missingInfoSet_le_card_of_isSufficientDataset hX hCopen hCconv hD'
  omega

end QuerySelectionBridges

end Papers.arxiv_2602_15365
