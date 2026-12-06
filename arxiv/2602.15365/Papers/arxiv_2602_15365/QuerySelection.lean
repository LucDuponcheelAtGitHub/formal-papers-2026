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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2602_15365.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Query Selection and Minimal Sufficient Datasets under Query Constraints

This module formalizes the linear-algebraic lower bounds and minimal sufficient dataset
constructions under structural constraints on the query set `Q` (Section 4.2 and
Appendices C.2–C.3, C.5, C.7–C.13, F.3):

1. **Linear-algebraic foundation**: `finrank_inf_sup_le`, `subspace_le_orth_sup_iff_proj` (and
   `reachableSols_le_orth_sup_iff_proj`), `missingInfo` / `missingInfoSet`,
   `missingInfo_eq_finrank_sub`, `missingInfo_le_card`, and
   `relevantExtremalDirs_subset_vectorSpan_reachableSols`.
2. **Basis query sets**: `basisQuerySubset` and `basisQuerySet` (`basisQuerySet_covers`,
   `basisQuerySubset_subset_of_le_span`, `basisQuerySet_card_le_of_le_span`, plus the explicit
   matrix-inverse characterization `isUnit_of_basis_cols`, `basis_repr_eq_inv_mulVec`,
   `mem_basisQuerySubset_iff_inv_mulVec`, `basisQuerySet_coe_eq_inv_mulVec`, and
   `basisQuerySet_eq_image_inv_mulVec`).
3. **Extreme-point query sets**: `extremePointsProjSubset` and `extremePointsQuerySet`
   (`extremePointsQuerySet_subset`, `extremePointsQuerySet_covers`,
   `extremePointsQuerySet_card_eq`).
4. **Vector-space query sets**: `vecSpaceQuerySet` (`vecSpaceQuerySet_subset`,
   `vecSpaceQuerySet_card_eq`, `vecSpaceQuerySet_covers`, `vecSpaceQuerySet_card_minimal`).
5. **Relatively open query sets**: the repaired perturbation lemma
   `exists_relOpen_finset_span_eq` (with explicit `LinearIndependent ℝ`, plus the 2D
   counterexample `relOpen_lemma_unrepaired_counterexample`),
   `exists_relOpen_covering_card_le_add_one`, `relOpenMinimalCover`,
   `relOpenMinimalCover_card_dichotomy`, and `relOpen_minimal_card_iff`.
6. **Convex query sets**: `span_intrinsicInterior_eq`, `isRelativelyOpen_intrinsicInterior`, and
   `convex_query_covering_card_le_add_one`.

## Source correspondence

Source: `OR_arxiv-4.tex` (`arXiv:2602.15365v1`, Section 4.2 and
Appendices C.2–C.3, C.5, C.7–C.13, F.3).
- Appendix F.3, Lemma 12: `finrank_inf_sup_le`.
- Section 4.2, Problem 1 & Lemma 1, and Appendix C.3: `subspace_le_orth_sup_iff_proj`,
  `reachableSols_le_orth_sup_iff_proj`, `reachableSols_le_orth_sup_span_iff_proj`.
- Section 4.2, Definition 7: `missingInfo`,
  `missingInfoSet`, `missingInfo_eq_finrank_sub`.
- Section 4.2, Lemma 2, and Appendix C.2:
  `missingInfo_le_card`, `missingInfo_le_ncard`, `missingInfoSet_le_card`,
  `relevantExtremalDirs_subset_vectorSpan_reachableSols`,
  `relevantExtremalDirs_subset_orth_sup_of_isSufficientDataset`,
  `missingInfo_relevantExtremalDirs_le_card_of_isSufficientDataset`,
  `missingInfoSet_le_card_of_relevantExtremalDirs_span`.
- Section 4.2.1 and Appendix C.5, Algorithm 6:
  `basisQuerySubset`, `basisQuerySet`, `basisQuerySet_covers`,
  `basisQuerySubset_subset_of_le_span`, `basisQuerySet_card_le_of_le_span`,
  `isUnit_of_basis_cols`, `basis_repr_eq_inv_mulVec`, `mem_basisQuerySubset_iff_inv_mulVec`,
  `basisQuerySet_coe_eq_inv_mulVec`, `basisQuerySet_eq_image_inv_mulVec`.
- Section 4.2.1, Algorithm 3, and Appendices C.7–C.8:
  `exists_linearIndepOn_proj_extremePoints`, `extremePointsProjSubset`,
  `extremePointsQuerySet`, `extremePointsQuerySet_subset`, `extremePointsQuerySet_covers`,
  `extremePointsQuerySet_card_le`, `extremePointsQuerySet_card_eq`.
- Section 4.2.2, Algorithm 4 & Proposition 8, and Appendix C.9: `exists_vecSpace_minimal_cover`,
  `vecSpaceQuerySet`, `vecSpaceQuerySet_subset`, `vecSpaceQuerySet_card_eq`,
  `vecSpaceQuerySet_covers`, `vecSpaceQuerySet_subset_sup_orthogonal`,
  `vecSpaceQuerySet_linearIndepOn_proj`, `vecSpaceQuerySet_linearIndepOn`,
  `vecSpaceQuerySet_card_minimal`.
- Section 4.2.2, Lemma 3, Corollary 2, Algorithm 5 & Proposition 9, and Appendices C.10–C.12
  (`\label{equivalent data set open}` repaired with `LinearIndependent ℝ`):
  `exists_relOpen_finset_span_eq`, `exists_relOpen_finset_of_linearIndependent`,
  `exists_relOpen_finset_span_eq_of_finset`, `exists_relOpen_minimal_cover`,
  `exists_relOpen_covering_card_le_add_one`, `relOpenMinimalCover`,
  `relOpenMinimalCover_subset`, `relOpenMinimalCover_covers`,
  `relOpenMinimalCover_card_dichotomy`, `relOpenMinimalCover_card_le`,
  `relOpen_minimal_card_iff`.
  Note on Lemma 3: the source omitted linear independence of
  `D` (false without it; see `relOpen_lemma_unrepaired_counterexample`), and Algorithm 5
  implicitly assumes `0 < missingInfo A V` in the
  empty-intersection branch (when `missingInfo A V = 0`, `∅ ⊆ Q` already covers `A` with
  cardinality `0`).
- Section 4.2.2 and Appendix C.13 (convex query sets): `isRelativelyOpen_intrinsicInterior`,
  `span_intrinsicInterior_eq`, `convex_query_covering_card_le_add_one`.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix Pointwise InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2602_15365

/-! ### 1. Linear-algebraic foundation and missing information -/

section LinearAlgebraFoundation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Dimension inequality for intersections with a sum of subspaces:
`finrank ℝ ↥(A ⊓ (B ⊔ C)) ≤ finrank ℝ ↥(A ⊓ B) + finrank ℝ C`. -/
theorem finrank_inf_sup_le (A B C : Submodule ℝ E) :
    Module.finrank ℝ ↥(A ⊓ (B ⊔ C)) ≤ Module.finrank ℝ ↥(A ⊓ B) + Module.finrank ℝ C := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A (B ⊔ C)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq B C
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hle : Module.finrank ℝ ↥(A ⊔ B) ≤ Module.finrank ℝ ↥(A ⊔ (B ⊔ C)) :=
    Submodule.finrank_mono (sup_le le_sup_left (le_sup_left.trans le_sup_right))
  linarith

/-- In a finite-dimensional inner product space, `(V ⊓ Fᗮ)ᗮ = Vᗮ ⊔ F`. -/
theorem orthogonal_inf_orthogonal_eq_sup (V F : Submodule ℝ E) : (V ⊓ Fᗮ)ᗮ = Vᗮ ⊔ F := by
  apply le_antisymm
  · rw [← Submodule.orthogonal_orthogonal (Vᗮ ⊔ F)]
    refine Submodule.orthogonal_le (le_inf ?_ (Submodule.orthogonal_le le_sup_right))
    exact (Submodule.orthogonal_le le_sup_left).trans (by rw [Submodule.orthogonal_orthogonal])
  · exact sup_le (Submodule.orthogonal_le inf_le_left)
      ((Submodule.le_orthogonal_orthogonal F).trans (Submodule.orthogonal_le inf_le_right))

/-- **Projection equivalence**: `A ≤ Vᗮ ⊔ D_sp` holds iff the orthogonal projection of `A` onto `V`
is contained in the orthogonal projection of `D_sp` onto `V`. -/
theorem subspace_le_orth_sup_iff_proj (A V D_sp : Submodule ℝ E) :
    A ≤ Vᗮ ⊔ D_sp ↔
      A.map V.starProjection.toLinearMap ≤ D_sp.map V.starProjection.toLinearMap := by
  constructor
  · intro h y hy
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨b, hb, d, hd, had⟩ := Submodule.mem_sup.mp (h ha)
    refine Submodule.mem_map.mpr ⟨d, hd, ?_⟩
    change V.starProjection d = V.starProjection a
    rw [← had, map_add, (V.starProjection_apply_eq_zero_iff).mpr hb, zero_add]
  · intro h a ha
    obtain ⟨d, hd, hda⟩ := Submodule.mem_map.mp (h (Submodule.mem_map_of_mem ha))
    change V.starProjection d = V.starProjection a at hda
    have hker : a - d ∈ Vᗮ := by
      rw [← V.starProjection_apply_eq_zero_iff, map_sub, hda, sub_self]
    rw [← sub_add_cancel a d]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hker) (Submodule.mem_sup_right hd)

/-- Specialization of `subspace_le_orth_sup_iff_proj` to `vectorSpan ℝ (reachableSols X C)` and
`vectorSpan ℝ C`. -/
theorem reachableSols_le_orth_sup_iff_proj (X C : Set E) (D_sp : Submodule ℝ E) :
    vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ D_sp ↔
      (vectorSpan ℝ (reachableSols X C)).map (vectorSpan ℝ C).starProjection.toLinearMap ≤
        D_sp.map (vectorSpan ℝ C).starProjection.toLinearMap :=
  subspace_le_orth_sup_iff_proj (vectorSpan ℝ (reachableSols X C)) (vectorSpan ℝ C) D_sp

/-- Specialization of `subspace_le_orth_sup_iff_proj` to `Submodule.span ℝ Q` and
`Submodule.span ℝ D`. -/
theorem reachableSols_le_orth_sup_span_iff_proj (X C Q D : Set E) :
    (vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ Q ∧
      vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D) ↔
      ((vectorSpan ℝ (reachableSols X C)).map (vectorSpan ℝ C).starProjection.toLinearMap ≤
        (Submodule.span ℝ Q).map (vectorSpan ℝ C).starProjection.toLinearMap ∧
      (vectorSpan ℝ (reachableSols X C)).map (vectorSpan ℝ C).starProjection.toLinearMap ≤
        (Submodule.span ℝ D).map (vectorSpan ℝ C).starProjection.toLinearMap) := by
  rw [reachableSols_le_orth_sup_iff_proj, reachableSols_le_orth_sup_iff_proj]

/-- **Missing information** of `(A, V)`: dimension of the projection of `A` onto `V`. -/
noncomputable def missingInfo (A V : Submodule ℝ E) : ℕ :=
  Module.finrank ℝ ↥(A.map V.starProjection.toLinearMap)

/-- Definitional unfolding of `missingInfo`. -/
theorem missingInfo_def (A V : Submodule ℝ E) :
    missingInfo A V = Module.finrank ℝ ↥(A.map V.starProjection.toLinearMap) := rfl

/-- Missing information `r(X, C)` of `(X, C)`:
`missingInfo (vectorSpan ℝ (reachableSols X C)) (vectorSpan ℝ C)`. -/
noncomputable def missingInfoSet (X C : Set E) : ℕ :=
  missingInfo (vectorSpan ℝ (reachableSols X C)) (vectorSpan ℝ C)

/-- Definitional unfolding of `missingInfoSet`. -/
theorem missingInfoSet_def (X C : Set E) :
    missingInfoSet X C = missingInfo (vectorSpan ℝ (reachableSols X C)) (vectorSpan ℝ C) := rfl

/-- Rank-nullity identity: `missingInfo A V + finrank ℝ ↥(A ⊓ Vᗮ) = finrank ℝ A`. -/
theorem missingInfo_add_finrank_inf_orthogonal (A V : Submodule ℝ E) :
    missingInfo A V + Module.finrank ℝ ↥(A ⊓ Vᗮ) = Module.finrank ℝ A := by
  let f : A →ₗ[ℝ] E := V.starProjection.toLinearMap.comp A.subtype
  have hrange : LinearMap.range f = A.map V.starProjection.toLinearMap := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map, Subtype.exists]
    exact exists_congr fun a ↦ ⟨fun ⟨ha, h⟩ ↦ ⟨ha, h⟩, fun ⟨ha, h⟩ ↦ ⟨ha, h⟩⟩
  have hker : LinearMap.ker f = (A ⊓ Vᗮ).comap A.subtype := by
    ext ⟨a, ha⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mem_comap,
      Submodule.mem_inf, ha, true_and, f]
    exact V.starProjection_apply_eq_zero_iff
  have hker_equiv : LinearMap.ker f ≃ₗ[ℝ] ↥(A ⊓ Vᗮ) :=
    hker ▸ Submodule.comapSubtypeEquivOfLe inf_le_left
  rw [missingInfo_def, ← hrange, ← hker_equiv.finrank_eq]
  exact LinearMap.finrank_range_add_finrank_ker f

/-- Missing-information rank-nullity formula:
`missingInfo A V = finrank ℝ A - finrank ℝ ↥(A ⊓ Vᗮ)`. -/
theorem missingInfo_eq_finrank_sub (A V : Submodule ℝ E) :
    missingInfo A V = Module.finrank ℝ A - Module.finrank ℝ ↥(A ⊓ Vᗮ) := by
  have h := missingInfo_add_finrank_inf_orthogonal A V; omega

/-- Rank-nullity formula for `missingInfoSet X C`. -/
theorem missingInfoSet_eq_finrank_sub (X C : Set E) :
    missingInfoSet X C =
      Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C)) -
        Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C) ⊓ (vectorSpan ℝ C)ᗮ) :=
  missingInfo_eq_finrank_sub _ _

/-- `missingInfo A V = 0` iff `A ≤ Vᗮ`. -/
theorem missingInfo_eq_zero_iff (A V : Submodule ℝ E) : missingInfo A V = 0 ↔ A ≤ Vᗮ := by
  rw [missingInfo_def, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  refine ⟨fun h a ha ↦ (V.starProjection_apply_eq_zero_iff).mp (h _ (Submodule.mem_map_of_mem ha)),
    fun h y hy ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hy
  exact (V.starProjection_apply_eq_zero_iff).mpr (h ha)

/-- `0 < missingInfo A V` iff `¬ A ≤ Vᗮ`. -/
theorem missingInfo_pos_iff (A V : Submodule ℝ E) : 0 < missingInfo A V ↔ ¬ A ≤ Vᗮ := by
  rw [Nat.pos_iff_ne_zero, ne_eq, missingInfo_eq_zero_iff]

/-- **Lower bound on sufficient dataset size**: if `A ≤ Vᗮ ⊔ span D`, then
`missingInfo A V ≤ D.card`. -/
theorem missingInfo_le_card (A V : Submodule ℝ E) {D : Finset E}
    (h : A ≤ Vᗮ ⊔ Submodule.span ℝ (D : Set E)) : missingInfo A V ≤ D.card := by
  have hproj := (subspace_le_orth_sup_iff_proj A V (Submodule.span ℝ (D : Set E))).mp h
  calc missingInfo A V
      ≤ Module.finrank ℝ ↥((Submodule.span ℝ (D : Set E)).map V.starProjection.toLinearMap) :=
        Submodule.finrank_mono hproj
    _ ≤ Module.finrank ℝ ↥(Submodule.span ℝ (D : Set E)) := Submodule.finrank_map_le _ _
    _ ≤ D.card := finrank_span_finset_le_card D

/-- Set-based version of `missingInfo_le_card` for a finite set `D : Set E`. -/
theorem missingInfo_le_ncard (A V : Submodule ℝ E) {D : Set E} (hD : D.Finite)
    (h : A ≤ Vᗮ ⊔ Submodule.span ℝ D) : missingInfo A V ≤ D.ncard := by
  have hfin : missingInfo A V ≤ hD.toFinset.card :=
    missingInfo_le_card A V (by simpa [hD.coe_toFinset] using h)
  simpa [Set.ncard_eq_toFinset_card _ hD] using hfin

/-- `missingInfoSet` lower bound for any `D : Finset E` covering `vectorSpan ℝ (reachableSols X C)`
modulo `(vectorSpan ℝ C)ᗮ`. -/
theorem missingInfoSet_le_card (X C : Set E) {D : Finset E}
    (h : vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (D : Set E)) :
    missingInfoSet X C ≤ D.card :=
  missingInfo_le_card _ _ h

omit [FiniteDimensional ℝ E] in
/-- Every relevant extreme direction `δ ∈ relevantExtremalDirs X C` belongs to
`vectorSpan ℝ (reachableSols X C)`. -/
theorem relevantExtremalDirs_subset_vectorSpan_reachableSols (X C : Set E) :
    relevantExtremalDirs X C ⊆ (vectorSpan ℝ (reachableSols X C) : Set E) := by
  rintro δ ⟨xStar, -, ⟨x', hx', -, -, rfl⟩, ⟨v, hvface, hvC⟩⟩
  have hxStar_opt : xStar ∈ optimalSet X v := hvface.1
  have hx'_opt : x' ∈ optimalSet X v := by
    refine ⟨extremePoints_subset hx', fun y hy ↦ ?_⟩
    have h0 : ⟪v, x' - xStar⟫_ℝ = 0 := hvface.2
    rw [inner_sub_right, sub_eq_zero] at h0
    exact h0 ▸ hxStar_opt.2 y hy
  exact vsub_mem_vectorSpan ℝ (mem_reachableSols_iff.mpr ⟨v, hvC, hx'_opt⟩)
    (mem_reachableSols_iff.mpr ⟨v, hvC, hxStar_opt⟩)

/-- For a relatively open set `C`, any sufficient dataset `D` satisfies
`relevantExtremalDirs X C ⊆ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D`. -/
theorem relevantExtremalDirs_subset_orth_sup_of_isSufficientDataset {X C D : Set E}
    (hCopen : IsRelativelyOpen C) (hD : IsSufficientDataset X C D) :
    relevantExtremalDirs X C ⊆ ((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D : Submodule ℝ E) := by
  classical
  rintro δ ⟨xStar, -, hδ_ext, ⟨v, hvface, hvC⟩⟩
  let F : Submodule ℝ E := Submodule.span ℝ D
  let V : Submodule ℝ E := vectorSpan ℝ C
  have hmem_orth : δ ∈ (V ⊓ Fᗮ)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro δ₀ hδ₀
    by_contra hne
    obtain ⟨ε, hε, hball⟩ := isRelativelyOpen_iff_ball.mp hCopen v hvC
    let dir : E := if ⟪δ₀, δ⟫_ℝ < 0 then δ₀ else -δ₀
    have hdir_mem : dir ∈ V ⊓ Fᗮ := by
      dsimp [dir]; split_ifs <;> [exact hδ₀; exact (V ⊓ Fᗮ).neg_mem hδ₀]
    have hdir_neg : ⟪dir, δ⟫_ℝ < 0 := by
      dsimp [dir]
      split_ifs with hlt
      · exact hlt
      · rw [inner_neg_left]
        have hne' : ⟪δ₀, δ⟫_ℝ ≠ 0 := fun h0 ↦ hne (by rw [real_inner_comm, h0])
        linarith [lt_of_le_of_ne (not_lt.mp hlt) hne'.symm]
    have hdir_ne : dir ≠ 0 := fun h0 ↦ by
      rw [h0, inner_zero_left] at hdir_neg; exact lt_irrefl 0 hdir_neg
    let t : ℝ := ε / (2 * ‖dir‖)
    have ht_pos : 0 < t := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hdir_ne))
    let v' : E := v + t • dir
    have hv'_ball : v' ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, dist_eq_norm, show v' - v = t • dir by simp [v'], norm_smul,
        Real.norm_of_nonneg ht_pos.le, show ε / (2 * ‖dir‖) * ‖dir‖ = ε / 2 by
          field_simp [norm_ne_zero_iff.mpr hdir_ne]]
      linarith
    have hv'_aff : v' ∈ (affineSpan ℝ C : Set E) := by
      rw [affineSpan_eq_vadd_vectorSpan hvC, Set.mem_vadd_set]
      exact ⟨t • dir, V.smul_mem t hdir_mem.1, by simp [v', vadd_eq_add]⟩
    have hproj : F.starProjection v = F.starProjection v' := by
      rw [eq_comm, ← sub_eq_zero, ← map_sub]
      apply (F.starProjection_apply_eq_zero_iff).mpr
      change v + t • dir - v ∈ Fᗮ
      rw [add_sub_cancel_left]; exact Fᗮ.smul_mem t hdir_mem.2
    have hxStar_opt' : xStar ∈ optimalSet X v' :=
      (isSufficientDataset_iff_proj.mp hD) v hvC v' (hball ⟨hv'_ball, hv'_aff⟩) hproj ▸ hvface.1
    have hle := hxStar_opt'.2 (xStar + δ)
      (extremePoints_subset (point_add_mem_extremePoints_of_mem_extremalDirs hδ_ext))
    have hinner_v' : ⟪v', δ⟫_ℝ < 0 := by
      rw [show v' = v + t • dir from rfl, inner_add_left, real_inner_smul_left, hvface.2, zero_add]
      exact mul_neg_of_pos_of_neg ht_pos hdir_neg
    rw [inner_add_right] at hle; linarith
  rwa [orthogonal_inf_orthogonal_eq_sup] at hmem_orth

/-- For a relatively open set `C`, any finite sufficient dataset `D` has cardinality at least
`missingInfo (Submodule.span ℝ (relevantExtremalDirs X C)) (vectorSpan ℝ C)`. -/
theorem missingInfo_relevantExtremalDirs_le_card_of_isSufficientDataset {X C : Set E}
    (hCopen : IsRelativelyOpen C) {D : Finset E} (hD : IsSufficientDataset X C (D : Set E)) :
    missingInfo (Submodule.span ℝ (relevantExtremalDirs X C)) (vectorSpan ℝ C) ≤ D.card :=
  missingInfo_le_card _ _
    (Submodule.span_le.mpr (relevantExtremalDirs_subset_orth_sup_of_isSufficientDataset hCopen hD))

/-- For a relatively open set `C` where `relevantExtremalDirs X C` spans
`vectorSpan ℝ (reachableSols X C)`, every finite sufficient dataset `D` satisfies
`missingInfoSet X C ≤ D.card`. -/
theorem missingInfoSet_le_card_of_relevantExtremalDirs_span {X C : Set E}
    (hCopen : IsRelativelyOpen C)
    (hspan : vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ (relevantExtremalDirs X C))
    {D : Finset E} (hD : IsSufficientDataset X C (D : Set E)) :
    missingInfoSet X C ≤ D.card :=
  missingInfoSet_le_card X C (hspan.trans (Submodule.span_le.mpr
    (relevantExtremalDirs_subset_orth_sup_of_isSufficientDataset hCopen hD)))

end LinearAlgebraFoundation

/-! ### 2. Basis query sets (Section 4.2.1, Algorithm 6 in Appendix C.5) -/

section BasisQuerySelection

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Indices `i : Fin d` where at least one vector `v j` has a nonzero `B`-coordinate. -/
noncomputable def basisQuerySubset {d k : ℕ} (B : Module.Basis (Fin d) ℝ E) (v : Fin k → E) :
    Finset (Fin d) := by
  classical exact Finset.univ.filter fun i ↦ ∃ j : Fin k, B.repr (v j) i ≠ 0

/-- Coercion characterization of `basisQuerySubset`. -/
theorem basisQuerySubset_coe {d k : ℕ} (B : Module.Basis (Fin d) ℝ E) (v : Fin k → E) :
    (basisQuerySubset B v : Set (Fin d)) = {i | ∃ j : Fin k, B.repr (v j) i ≠ 0} := by
  classical ext i; simp [basisQuerySubset]

/-- Membership characterization for `basisQuerySubset`. -/
@[simp, grind =]
theorem mem_basisQuerySubset_iff {d k : ℕ} {B : Module.Basis (Fin d) ℝ E} {v : Fin k → E}
    {i : Fin d} : i ∈ basisQuerySubset B v ↔ ∃ j : Fin k, B.repr (v j) i ≠ 0 := by
  classical simp [basisQuerySubset]

/-- Subset of basis vectors `{B i | i ∈ basisQuerySubset B v}` selected for `v`. -/
noncomputable def basisQuerySet {d k : ℕ} (B : Module.Basis (Fin d) ℝ E) (v : Fin k → E) :
    Finset E := by
  classical exact (basisQuerySubset B v).image fun i ↦ B i

/-- Coercion characterization of `basisQuerySet`. -/
theorem basisQuerySet_coe {d k : ℕ} (B : Module.Basis (Fin d) ℝ E) (v : Fin k → E) :
    (basisQuerySet B v : Set E) = (fun i ↦ B i) '' (basisQuerySubset B v : Set (Fin d)) := by
  classical ext x; simp [basisQuerySet]

/-- Membership characterization for `basisQuerySet`. -/
@[simp, grind =]
theorem mem_basisQuerySet_iff {d k : ℕ} {B : Module.Basis (Fin d) ℝ E} {v : Fin k → E} {x : E} :
    x ∈ basisQuerySet B v ↔ ∃ i ∈ basisQuerySubset B v, B i = x := by
  classical simp [basisQuerySet]

/-- Every element of `basisQuerySet B v` belongs to `Set.range B`. -/
theorem basisQuerySet_subset_range {d k : ℕ} (B : Module.Basis (Fin d) ℝ E) (v : Fin k → E) :
    (basisQuerySet B v : Set E) ⊆ Set.range B := by
  rintro x hx; obtain ⟨i, _, rfl⟩ := mem_basisQuerySet_iff.mp (Finset.mem_coe.mp hx)
  exact Set.mem_range_self i

/-- The cardinality of `basisQuerySet B v` equals the cardinality of `basisQuerySubset B v`. -/
theorem basisQuerySet_card_eq {d k : ℕ} (B : Module.Basis (Fin d) ℝ E) (v : Fin k → E) :
    (basisQuerySet B v).card = (basisQuerySubset B v).card := by
  rw [← Set.ncard_coe_finset, basisQuerySet_coe, Set.InjOn.ncard_image B.injective.injOn,
    Set.ncard_coe_finset]

/-- **Sufficiency of `basisQuerySet`**: if `Set.range v` spans `A`, then
`A ≤ Submodule.span ℝ (basisQuerySet B v : Set E)`. -/
theorem basisQuerySet_covers {d k : ℕ} (B : Module.Basis (Fin d) ℝ E) (v : Fin k → E)
    {A : Submodule ℝ E} (hspan : A ≤ Submodule.span ℝ (Set.range v)) :
    A ≤ Submodule.span ℝ (basisQuerySet B v : Set E) := by
  refine hspan.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩; rw [← B.sum_repr (v j)]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : B.repr (v j) i = 0
  · rw [hi, zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (mem_basisQuerySet_iff.mpr ⟨i, mem_basisQuerySubset_iff.mpr ⟨j, hi⟩, rfl⟩)))

/-- **Optimality of `basisQuerySubset`**: if `Set.range v ⊆ A` and `A ≤ span (B '' S)`, then
`basisQuerySubset B v ⊆ S`. -/
theorem basisQuerySubset_subset_of_le_span {d k : ℕ} (B : Module.Basis (Fin d) ℝ E)
    (v : Fin k → E) {A : Submodule ℝ E} (hv : Set.range v ⊆ A) {S : Set (Fin d)}
    (hcov : A ≤ Submodule.span ℝ (B '' S)) : (basisQuerySubset B v : Set (Fin d)) ⊆ S := by
  intro i hi; obtain ⟨j, hjne⟩ := mem_basisQuerySubset_iff.mp (Finset.mem_coe.mp hi)
  have hzero : ∀ w ∈ Submodule.span ℝ (B '' S), i ∉ S → B.repr w i = 0 := fun w hw hiS ↦ by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx; have his : s ≠ i := fun h ↦ hiS (h ▸ hs)
      rw [B.repr_self, Finsupp.single_eq_of_ne his.symm]
    | zero => simp | add _ _ _ _ hx hy => simp [hx, hy] | smul _ _ _ hx => simp [hx]
  by_contra hiS; exact hjne (hzero (v j) (hcov (hv (Set.mem_range_self j))) hiS)

/-- **Minimality of `basisQuerySet`**: any subset `D ⊆ Set.range B` whose span contains `A` (with
`Set.range v ⊆ A`) has cardinality at least `(basisQuerySet B v).card`. -/
theorem basisQuerySet_card_le_of_le_span {d k : ℕ} (B : Module.Basis (Fin d) ℝ E) (v : Fin k → E)
    {A : Submodule ℝ E} (hv : Set.range v ⊆ A) {D : Finset E} (hDQ : (D : Set E) ⊆ Set.range B)
    (hcov : A ≤ Submodule.span ℝ (D : Set E)) : (basisQuerySet B v).card ≤ D.card := by
  classical
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ B i ∈ D
  have himg : (D : Set E) = B '' (S : Set (Fin d)) := by
    ext x
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi, heq⟩ ↦ heq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩
    obtain ⟨i, rfl⟩ := hDQ hx
    exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩), rfl⟩
  have hsub : basisQuerySubset B v ⊆ S := fun i hi ↦ Finset.mem_coe.mp
    (basisQuerySubset_subset_of_le_span B v hv (himg ▸ hcov) (Finset.mem_coe.mpr hi))
  have hScard : S.card ≤ D.card :=
    (Finset.card_image_of_injective S B.injective).symm.trans_le (Finset.card_le_card fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hi).2)
  rw [basisQuerySet_card_eq]; exact (Finset.card_le_card hsub).trans hScard

private noncomputable abbrev basisInvMatrix {d : ℕ}
    (B : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ B.repr (EuclideanSpace.single j (1 : ℝ)) i

private lemma basisCols_mul_basisInvMatrix {d : ℕ}
    (B : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ j i, Q i j = B j i) :
    Q * basisInvMatrix B = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ l : Fin d, B.repr (EuclideanSpace.single j (1 : ℝ)) l • B l) i =
      (EuclideanSpace.single j (1 : ℝ)) i := by
    rw [B.sum_repr]
  have hcoord : ∑ l : Fin d, Q i l * basisInvMatrix B l j =
      (∑ l : Fin d, B.repr (EuclideanSpace.single j (1 : ℝ)) l • B l) i := by
    change ∑ l : Fin d, Q i l * B.repr (EuclideanSpace.single j (1 : ℝ)) l =
      (∑ l : Fin d, B.repr (EuclideanSpace.single j (1 : ℝ)) l • B l).ofLp i
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hQ l i, mul_comm]
  rw [hcoord, hsum]
  change (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ)) i = if i = j then 1 else 0
  rw [Pi.single_apply, eq_comm]

private lemma basisInvMatrix_mul_basisCols {d : ℕ}
    (B : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ j i, Q i j = B j i) :
    basisInvMatrix B * Q = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hdecomp : B j = ∑ l : Fin d, B j l • EuclideanSpace.single l (1 : ℝ) := by
    ext r
    change (B j).ofLp r = (∑ l : Fin d, B j l • EuclideanSpace.single l (1 : ℝ)).ofLp r
    rw [WithLp.ofLp_sum]
    simp [Finset.sum_apply, WithLp.ofLp_smul, Pi.single_apply]
  have hrepr : B.repr (B j) i =
      ∑ l : Fin d, basisInvMatrix B i l * Q l j := by
    have hlin : ∀ s : Finset (Fin d),
        B.repr (∑ l ∈ s, B j l • EuclideanSpace.single l (1 : ℝ)) i =
          ∑ l ∈ s, basisInvMatrix B i l * Q l j := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, map_add, Finsupp.add_apply, ih, Finset.sum_insert ha,
          map_smul, Finsupp.smul_apply, smul_eq_mul, hQ j a, mul_comm]
    simpa [← hdecomp] using hlin Finset.univ
  rw [← hrepr, B.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

/-- When the columns of `Q : Matrix (Fin d) (Fin d) ℝ` are the basis vectors `B 0, ..., B (d - 1)`,
`Q` is invertible (`IsUnit Q`). -/
theorem isUnit_of_basis_cols {d : ℕ} (B : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ j i, Q i j = B j i) : IsUnit Q :=
  ⟨⟨Q, basisInvMatrix B, basisCols_mul_basisInvMatrix B hQ,
    basisInvMatrix_mul_basisCols B hQ⟩, rfl⟩

/-- Coordinate representation in a basis `B` of `EuclideanSpace ℝ (Fin d)` via `Q⁻¹ *ᵥ w.ofLp`,
where the columns of `Q` are `B 0, ..., B (d - 1)`. -/
theorem basis_repr_eq_inv_mulVec {d : ℕ} (B : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ j i, Q i j = B j i)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    B.repr w i = (Q⁻¹ *ᵥ w.ofLp) i := by
  have hinv : Q⁻¹ = basisInvMatrix B :=
    Matrix.inv_eq_right_inv (basisCols_mul_basisInvMatrix B hQ)
  rw [hinv, Matrix.mulVec, dotProduct]
  have hdecomp : w = ∑ l : Fin d, w l • EuclideanSpace.single l (1 : ℝ) := by
    ext r
    change w.ofLp r = (∑ l : Fin d, w l • EuclideanSpace.single l (1 : ℝ)).ofLp r
    rw [WithLp.ofLp_sum]
    simp [Finset.sum_apply, WithLp.ofLp_smul, Pi.single_apply]
  have hlin : ∀ s : Finset (Fin d),
      B.repr (∑ l ∈ s, w l • EuclideanSpace.single l (1 : ℝ)) i =
        ∑ l ∈ s, basisInvMatrix B i l * w l := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add, Finsupp.add_apply, ih, Finset.sum_insert ha,
        map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simpa [← hdecomp] using hlin Finset.univ

/-- **Matrix-inverse membership characterization for `basisQuerySubset`**: when the columns of
`Q` form basis `B`, index `i` is
selected iff `(Q⁻¹ *ᵥ (v j).ofLp) i ≠ 0` (equivalently
`(Q⁻¹ *ᵥ (v j).ofLp) ⬝ᵥ Pi.single i 1 ≠ 0`) for some `j`. -/
theorem mem_basisQuerySubset_iff_inv_mulVec {d k : ℕ}
    (B : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ j i, Q i j = B j i)
    (v : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    i ∈ basisQuerySubset B v ↔ ∃ j : Fin k, (Q⁻¹ *ᵥ (v j).ofLp) i ≠ 0 := by
  simp only [mem_basisQuerySubset_iff, basis_repr_eq_inv_mulVec B hQ]

/-- **Set-valued basis-query formula for `basisQuerySet`**: when the columns of `Q` form basis `B`,
`basisQuerySet B v` consists of all `B i` such that `(Q⁻¹ *ᵥ (v j).ofLp) ⬝ᵥ Pi.single i 1 ≠ 0`
for some `j`. -/
theorem basisQuerySet_coe_eq_inv_mulVec {d k : ℕ}
    (B : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ j i, Q i j = B j i)
    (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    (basisQuerySet B v : Set (EuclideanSpace ℝ (Fin d))) =
      {B i | (i : Fin d) (_ : ∃ j : Fin k, (Q⁻¹ *ᵥ (v j).ofLp) ⬝ᵥ Pi.single i (1 : ℝ) ≠ 0)} := by
  ext x
  simp only [Finset.mem_coe, mem_basisQuerySet_iff, mem_basisQuerySubset_iff_inv_mulVec B hQ,
    Set.mem_ofPred_eq, dotProduct_single, mul_one, exists_prop]

/-- **Finset basis-query formula for `basisQuerySet`**:
when the columns of `Q` form basis `B`, `basisQuerySet B v` equals the image under `B` of the
indices `i` where `(Q⁻¹ *ᵥ (v j).ofLp) ⬝ᵥ Pi.single i 1 ≠ 0` for some `j`. -/
theorem basisQuerySet_eq_image_inv_mulVec {d k : ℕ}
    (B : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ j i, Q i j = B j i)
    (v : Fin k → EuclideanSpace ℝ (Fin d))
    [DecidablePred fun i : Fin d ↦ ∃ j : Fin k, (Q⁻¹ *ᵥ (v j).ofLp) ⬝ᵥ Pi.single i (1 : ℝ) ≠ 0] :
    basisQuerySet B v =
      (Finset.univ.filter fun i : Fin d ↦
        ∃ j : Fin k, (Q⁻¹ *ᵥ (v j).ofLp) ⬝ᵥ Pi.single i (1 : ℝ) ≠ 0).image B := by
  ext x
  simp only [mem_basisQuerySet_iff, mem_basisQuerySubset_iff_inv_mulVec B hQ, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, dotProduct_single, mul_one]

end BasisQuerySelection

/-! ### 3. Extreme-point query sets (Section 4.2.1, Algorithm 3; Appendices C.7–C.8) -/

section ExtremePointsQuerySelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Existence of a subset `U' ⊆ U` whose projected differences
`(vectorSpan ℝ C).starProjection (u - x₀)` are linearly independent and span the same subspace
as those of `U`. -/
theorem exists_linearIndepOn_proj_extremePoints (C : Set E) (x₀ : E) (U : Finset E) :
    ∃ U' ⊆ U,
      LinearIndepOn ℝ (fun u ↦ (vectorSpan ℝ C).starProjection (u - x₀)) (U' : Set E) ∧
      Submodule.span ℝ ((fun u ↦ (vectorSpan ℝ C).starProjection (u - x₀)) '' (U : Set E)) =
        Submodule.span ℝ
          ((fun u ↦ (vectorSpan ℝ C).starProjection (u - x₀)) '' (U' : Set E)) := by
  classical
  let v : E → E := fun u ↦ (vectorSpan ℝ C).starProjection (u - x₀)
  obtain ⟨b, hbsub, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := ℝ) (v := v)
    (s := ∅) (t := (U : Set E)) (linearIndepOn_empty ℝ v) (Set.empty_subset _)
  have hbfin : b.Finite := U.finite_toSet.subset hbsub
  refine ⟨hbfin.toFinset, fun u hu ↦ hbsub (hbfin.mem_toFinset.mp hu),
    by rw [hbfin.coe_toFinset]; exact hli, by
      rw [hbfin.coe_toFinset]
      exact le_antisymm (Submodule.span_le.mpr hspan) (Submodule.span_mono (Set.image_mono hbsub))⟩

/-- Subset of `U` whose projections `(vectorSpan ℝ C).starProjection (u - x₀)` form a basis of the
projected span of `(· - x₀) '' U`. -/
noncomputable def extremePointsProjSubset (C : Set E) (x₀ : E) (U : Finset E) : Finset E :=
  (exists_linearIndepOn_proj_extremePoints C x₀ U).choose

/-- Elements of `extremePointsProjSubset C x₀ U` belong to `U`. -/
theorem extremePointsProjSubset_subset (C : Set E) (x₀ : E) (U : Finset E) :
    extremePointsProjSubset C x₀ U ⊆ U :=
  (exists_linearIndepOn_proj_extremePoints C x₀ U).choose_spec.1

/-- The projected differences on `extremePointsProjSubset C x₀ U` are linearly independent. -/
theorem extremePointsProjSubset_linearIndepOn (C : Set E) (x₀ : E) (U : Finset E) :
    LinearIndepOn ℝ (fun u ↦ (vectorSpan ℝ C).starProjection (u - x₀))
      (extremePointsProjSubset C x₀ U : Set E) :=
  (exists_linearIndepOn_proj_extremePoints C x₀ U).choose_spec.2.1

/-- The projected differences on `extremePointsProjSubset C x₀ U` span the same subspace as on `U`.
-/
theorem extremePointsProjSubset_span_eq (C : Set E) (x₀ : E) (U : Finset E) :
    Submodule.span ℝ ((fun u ↦ (vectorSpan ℝ C).starProjection (u - x₀)) ''
        (extremePointsProjSubset C x₀ U : Set E)) =
      Submodule.span ℝ ((fun u ↦ (vectorSpan ℝ C).starProjection (u - x₀)) '' (U : Set E)) :=
  (exists_linearIndepOn_proj_extremePoints C x₀ U).choose_spec.2.2.symm

/-- `x₀` cannot belong to `extremePointsProjSubset C x₀ U`, since `(x₀ - x₀)` projects to `0`. -/
theorem notMem_extremePointsProjSubset (C : Set E) (x₀ : E) (U : Finset E) :
    x₀ ∉ extremePointsProjSubset C x₀ U := fun hx₀ ↦
  (extremePointsProjSubset_linearIndepOn C x₀ U).ne_zero (Finset.mem_coe.mpr hx₀) (by simp)

/-- Extreme-point query dataset `insert x₀ (extremePointsProjSubset C x₀ U)`. -/
noncomputable def extremePointsQuerySet (C : Set E) (x₀ : E) (U : Finset E) : Finset E := by
  classical exact insert x₀ (extremePointsProjSubset C x₀ U)

/-- Coercion characterization of `extremePointsQuerySet`. -/
theorem extremePointsQuerySet_coe (C : Set E) (x₀ : E) (U : Finset E) :
    (extremePointsQuerySet C x₀ U : Set E) =
      insert x₀ (extremePointsProjSubset C x₀ U : Set E) := by
  classical ext x; simp [extremePointsQuerySet]

/-- Membership characterization for `extremePointsQuerySet`. -/
@[simp, grind =]
theorem mem_extremePointsQuerySet_iff {C : Set E} {x₀ : E} {U : Finset E} {x : E} :
    x ∈ extremePointsQuerySet C x₀ U ↔ x = x₀ ∨ x ∈ extremePointsProjSubset C x₀ U := by
  classical simp [extremePointsQuerySet]

/-- Every element of `extremePointsQuerySet C x₀ U` is an extreme point of `X` when `x₀` and all
elements of `U` are extreme points of `X`. -/
theorem extremePointsQuerySet_subset {X C : Set E} {x₀ : E} {U : Finset E}
    (hx₀ : x₀ ∈ X.extremePoints ℝ) (hU : (U : Set E) ⊆ X.extremePoints ℝ) :
    (extremePointsQuerySet C x₀ U : Set E) ⊆ X.extremePoints ℝ := by
  intro x hx; rw [extremePointsQuerySet_coe] at hx
  rcases hx with rfl | hxU'
  · exact hx₀
  · exact hU (extremePointsProjSubset_subset C x₀ U hxU')

/-- **Coverage of `extremePointsQuerySet`**: if `(· - x₀) '' U` spans
`vectorSpan ℝ (reachableSols X C)`, then `extremePointsQuerySet C x₀ U` covers
`vectorSpan ℝ (reachableSols X C)` modulo `(vectorSpan ℝ C)ᗮ`. -/
theorem extremePointsQuerySet_covers {X C : Set E} {x₀ : E} {U : Finset E}
    (hspan : vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ ((· - x₀) '' (U : Set E))) :
    vectorSpan ℝ (reachableSols X C) ≤
      (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (extremePointsQuerySet C x₀ U : Set E) := by
  rw [reachableSols_le_orth_sup_iff_proj]
  refine (Submodule.map_mono hspan).trans ?_; rw [Submodule.map_span, Set.image_image]
  change Submodule.span ℝ ((fun u ↦ (vectorSpan ℝ C).starProjection (u - x₀)) '' (U : Set E)) ≤ _
  rw [← extremePointsProjSubset_span_eq C x₀ U, Submodule.span_le]; rintro _ ⟨u, hu, rfl⟩
  exact Submodule.mem_map_of_mem (Submodule.sub_mem _
    (Submodule.subset_span (mem_extremePointsQuerySet_iff.mpr (.inr hu)))
    (Submodule.subset_span (mem_extremePointsQuerySet_iff.mpr (.inl rfl))))

private lemma extremePointsQuerySet_card_eq_add_one (C : Set E) (x₀ : E) (U : Finset E) :
    (extremePointsQuerySet C x₀ U).card = (extremePointsProjSubset C x₀ U).card + 1 := by
  rw [← Set.ncard_coe_finset, extremePointsQuerySet_coe,
    Set.ncard_insert_of_notMem (Finset.mem_coe.not.mpr (notMem_extremePointsProjSubset C x₀ U))
      (extremePointsProjSubset C x₀ U).finite_toSet, Set.ncard_coe_finset]

/-- Cardinality of `extremePointsQuerySet C x₀ U` is at most `missingInfoSet X C + 1` whenever
`x₀ ∈ reachableSols X C` and `(U : Set E) ⊆ reachableSols X C`. -/
theorem extremePointsQuerySet_card_le {X C : Set E} {x₀ : E} {U : Finset E}
    (hx₀ : x₀ ∈ reachableSols X C) (hU : (U : Set E) ⊆ reachableSols X C) :
    (extremePointsQuerySet C x₀ U).card ≤ missingInfoSet X C + 1 := by
  let U' := extremePointsProjSubset C x₀ U
  let v : E → E := fun u ↦ (vectorSpan ℝ C).starProjection (u - x₀)
  have hli := extremePointsProjSubset_linearIndepOn C x₀ U
  have hspan_le : Submodule.span ℝ (v '' (U' : Set E)) ≤
      (vectorSpan ℝ (reachableSols X C)).map (vectorSpan ℝ C).starProjection.toLinearMap := by
    rw [Submodule.span_le]; rintro _ ⟨u, hu, rfl⟩
    exact Submodule.mem_map_of_mem
      (vsub_mem_vectorSpan ℝ (hU (extremePointsProjSubset_subset C x₀ U hu)) hx₀)
  have hcardU' : U'.card ≤ missingInfoSet X C := by
    have hfin := Submodule.finrank_mono hspan_le
    rw [finrank_span_set_eq_ncard hli.id_image, hli.injOn.ncard_image,
      Set.ncard_coe_finset] at hfin
    simpa [missingInfoSet_def, missingInfo_def] using hfin
  rw [extremePointsQuerySet_card_eq_add_one]
  exact Nat.add_le_add_right hcardU' 1

/-- Exact cardinality `missingInfoSet X C + 1` of `extremePointsQuerySet C x₀ U` when
`(· - x₀) '' U` spans `vectorSpan ℝ (reachableSols X C)` and `U ⊆ reachableSols X C`. -/
theorem extremePointsQuerySet_card_eq {X C : Set E} {x₀ : E} {U : Finset E}
    (hx₀ : x₀ ∈ reachableSols X C) (hU : (U : Set E) ⊆ reachableSols X C)
    (hspan : vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ ((· - x₀) '' (U : Set E))) :
    (extremePointsQuerySet C x₀ U).card = missingInfoSet X C + 1 := by
  refine le_antisymm (extremePointsQuerySet_card_le hx₀ hU) ?_
  let U' := extremePointsProjSubset C x₀ U
  have hspan_eq :
      (vectorSpan ℝ (reachableSols X C)).map (vectorSpan ℝ C).starProjection.toLinearMap =
        Submodule.span ℝ
          ((fun u ↦ (vectorSpan ℝ C).starProjection (u - x₀)) '' (U' : Set E)) := by
    refine le_antisymm ((Submodule.map_mono hspan).trans ?_) (Submodule.span_le.mpr ?_)
    · rw [Submodule.map_span, Set.image_image]
      change Submodule.span ℝ
        ((fun u ↦ (vectorSpan ℝ C).starProjection (u - x₀)) '' (U : Set E)) ≤ _
      rw [← extremePointsProjSubset_span_eq C x₀ U]
    · rintro _ ⟨u, hu, rfl⟩
      exact Submodule.mem_map_of_mem
        (vsub_mem_vectorSpan ℝ (hU (extremePointsProjSubset_subset C x₀ U hu)) hx₀)
  have hli := extremePointsProjSubset_linearIndepOn C x₀ U
  have hle : missingInfoSet X C ≤ U'.card := by
    rw [missingInfoSet_def, missingInfo_def, hspan_eq,
      finrank_span_set_eq_ncard hli.id_image, hli.injOn.ncard_image, Set.ncard_coe_finset]
  rw [extremePointsQuerySet_card_eq_add_one]
  exact Nat.add_le_add_right hle 1

end ExtremePointsQuerySelection

/-! ### 4. Vector-space query sets (Section 4.2.2, Algorithm 4 and Proposition 8) -/

section VectorSpaceQuerySelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Existence of a minimal sufficient finite subset `D ⊆ Q` of cardinality `missingInfo A V`
covering `A` modulo `Vᗮ` when `Q` is a submodule satisfying `A ≤ Vᗮ ⊔ Q`, with `D ⊆ A ⊔ Vᗮ`
and linearly independent elements and `V`-projections. -/
theorem exists_vecSpace_minimal_cover (A V Q : Submodule ℝ E) (hcov : A ≤ Vᗮ ⊔ Q) :
    ∃ D : Finset E, (D : Set E) ⊆ Q ∧ D.card = missingInfo A V ∧
      A ≤ Vᗮ ⊔ Submodule.span ℝ (D : Set E) ∧ (D : Set E) ⊆ (A ⊔ Vᗮ : Submodule ℝ E) ∧
      LinearIndepOn ℝ V.starProjection (D : Set E) ∧
      LinearIndepOn ℝ id (D : Set E) := by
  classical
  let P : Submodule ℝ E := A.map V.starProjection.toLinearMap
  let B : Module.Basis (Fin (missingInfo A V)) ℝ P := Module.finBasis ℝ P
  have hPQ : P ≤ Q.map V.starProjection.toLinearMap :=
    (subspace_le_orth_sup_iff_proj A V Q).mp hcov
  choose q hqQ hqproj using fun j : Fin (missingInfo A V) ↦ Submodule.mem_map.mp (hPQ (B j).2)
  have hqproj' : ∀ j, V.starProjection (q j) = (B j : E) := hqproj
  let D : Finset E := Finset.univ.image q
  have hq_inj : Function.Injective q := fun i j hij ↦
    B.injective (Subtype.ext (by rw [← hqproj' i, ← hqproj' j, hij]))
  have hli_proj :
      LinearIndependent ℝ (fun j : Fin (missingInfo A V) ↦ V.starProjection (q j)) := by
    rw [show (fun j : Fin (missingInfo A V) ↦ V.starProjection (q j)) =
      fun j ↦ (P.subtype (B j) : E) from funext hqproj']
    exact B.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
  have hD_coe : (D : Set E) = Set.range q := by ext x; simp [D]
  refine ⟨D, ?_, ?_, ?_, ?_, ?_,
      hD_coe ▸ (hli_proj.of_comp V.starProjection.toLinearMap).linearIndepOn_id⟩
  · rintro _ hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact hqQ j
  · rw [Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  · rw [subspace_le_orth_sup_iff_proj]; intro y hy
    have hy_eq : y = ∑ j : Fin (missingInfo A V), B.repr ⟨y, hy⟩ j • V.starProjection (q j) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, hqproj'] using
        congrArg Subtype.val (B.sum_repr ⟨y, hy⟩).symm
    rw [hy_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.mem_map_of_mem
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_univ j)))))
  · rintro _ hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨a, ha, hproj⟩ := Submodule.mem_map.mp (hqproj' j ▸ (B j).2 : V.starProjection (q j) ∈ P)
    change V.starProjection a = V.starProjection (q j) at hproj
    have hker : q j - a ∈ Vᗮ := by
      rw [← V.starProjection_apply_eq_zero_iff, map_sub, sub_eq_zero]; exact hproj.symm
    rw [← add_sub_cancel a (q j)]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hker)
  · rw [hD_coe]
    have hinj : Set.InjOn V.starProjection (Set.range q) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rw [hq_inj.eq_iff]
      exact B.injective (Subtype.ext ((hqproj' i).symm.trans (hij.trans (hqproj' j))))
    refine (linearIndepOn_iff_image hinj).mpr ?_
    rw [show V.starProjection '' Set.range q = Set.range (fun j ↦ V.starProjection (q j)) by
      ext y; simp]
    exact hli_proj.linearIndepOn_id

/-- Minimal sufficient query set inside a subspace `Q` covering `A` modulo `Vᗮ`. -/
noncomputable def vecSpaceQuerySet (A V Q : Submodule ℝ E) (hcov : A ≤ Vᗮ ⊔ Q) : Finset E :=
  (exists_vecSpace_minimal_cover A V Q hcov).choose

/-- Every element of `vecSpaceQuerySet A V Q hcov` belongs to `Q`. -/
theorem vecSpaceQuerySet_subset (A V Q : Submodule ℝ E) (hcov : A ≤ Vᗮ ⊔ Q) :
    (vecSpaceQuerySet A V Q hcov : Set E) ⊆ Q :=
  (exists_vecSpace_minimal_cover A V Q hcov).choose_spec.1

/-- `vecSpaceQuerySet A V Q hcov` has cardinality equal to `missingInfo A V`. -/
theorem vecSpaceQuerySet_card_eq (A V Q : Submodule ℝ E) (hcov : A ≤ Vᗮ ⊔ Q) :
    (vecSpaceQuerySet A V Q hcov).card = missingInfo A V :=
  (exists_vecSpace_minimal_cover A V Q hcov).choose_spec.2.1

/-- `vecSpaceQuerySet A V Q hcov` covers `A` modulo `Vᗮ`. -/
theorem vecSpaceQuerySet_covers (A V Q : Submodule ℝ E) (hcov : A ≤ Vᗮ ⊔ Q) :
    A ≤ Vᗮ ⊔ Submodule.span ℝ (vecSpaceQuerySet A V Q hcov : Set E) :=
  (exists_vecSpace_minimal_cover A V Q hcov).choose_spec.2.2.1

/-- Every element of `vecSpaceQuerySet A V Q hcov` belongs to `A ⊔ Vᗮ`. -/
theorem vecSpaceQuerySet_subset_sup_orthogonal (A V Q : Submodule ℝ E) (hcov : A ≤ Vᗮ ⊔ Q) :
    (vecSpaceQuerySet A V Q hcov : Set E) ⊆ (A ⊔ Vᗮ : Submodule ℝ E) :=
  (exists_vecSpace_minimal_cover A V Q hcov).choose_spec.2.2.2.1

/-- The projections onto `V` of elements of `vecSpaceQuerySet A V Q hcov` are linearly independent.
-/
theorem vecSpaceQuerySet_linearIndepOn_proj (A V Q : Submodule ℝ E) (hcov : A ≤ Vᗮ ⊔ Q) :
    LinearIndepOn ℝ V.starProjection (vecSpaceQuerySet A V Q hcov : Set E) :=
  (exists_vecSpace_minimal_cover A V Q hcov).choose_spec.2.2.2.2.1

/-- The elements of `vecSpaceQuerySet A V Q hcov` are linearly independent. -/
theorem vecSpaceQuerySet_linearIndepOn (A V Q : Submodule ℝ E) (hcov : A ≤ Vᗮ ⊔ Q) :
    LinearIndepOn ℝ id (vecSpaceQuerySet A V Q hcov : Set E) :=
  (exists_vecSpace_minimal_cover A V Q hcov).choose_spec.2.2.2.2.2

/-- **Minimality of `vecSpaceQuerySet`**: any finite subset `D` covering `A` modulo `Vᗮ` has
cardinality at least `(vecSpaceQuerySet A V Q hcov).card`. -/
theorem vecSpaceQuerySet_card_minimal (A V Q : Submodule ℝ E) (hcov : A ≤ Vᗮ ⊔ Q)
    {D : Finset E} (hD : A ≤ Vᗮ ⊔ Submodule.span ℝ (D : Set E)) :
    (vecSpaceQuerySet A V Q hcov).card ≤ D.card := by
  rw [vecSpaceQuerySet_card_eq]
  exact missingInfo_le_card A V hD

end VectorSpaceQuerySelection

/-! ### 5. Relatively open query sets (Lemma 3, Corollary 2, Algorithm 5, Proposition 9) -/

section RelOpenQuerySelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma span_eq_span_singleton_sup_vectorSpan {Q : Set E} {q₀ : E} (hq₀ : q₀ ∈ Q) :
    Submodule.span ℝ Q = (ℝ ∙ q₀) ⊔ vectorSpan ℝ Q := by
  refine le_antisymm (Submodule.span_le.mpr fun q hq ↦ ?_) (sup_le ?_ ?_)
  · rw [show q = q₀ + (q - q₀) by abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self q₀))
      (Submodule.mem_sup_right (vsub_mem_vectorSpan ℝ hq hq₀))
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.subset_span hq₀
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

omit [FiniteDimensional ℝ E] in
/-- **Repaired perturbation lemma for relatively open query sets**:
If `Q` is relatively open, `q₀ ∈ Q`, `Set.range d ⊆ Submodule.span ℝ Q`, and
`LinearIndependent ℝ (Fin.cons q₀ d)`, then there exists `d' : Fin t → E` such that
`∀ i, q₀ + d' i ∈ Q`, `LinearIndependent ℝ (Fin.cons q₀ d')`, and
`Submodule.span ℝ (Set.range (Fin.cons q₀ d')) = Submodule.span ℝ (Set.range (Fin.cons q₀ d))`. -/
theorem exists_relOpen_finset_span_eq {Q : Set E} (hQ : IsRelativelyOpen Q) {q₀ : E} (hq₀ : q₀ ∈ Q)
    {t : ℕ} {d : Fin t → E} (hdQ : Set.range d ⊆ (Submodule.span ℝ Q : Set E))
    (hdli : LinearIndependent ℝ (Fin.cons q₀ d)) :
    ∃ d' : Fin t → E, (∀ i, q₀ + d' i ∈ Q) ∧ LinearIndependent ℝ (Fin.cons q₀ d') ∧
      Submodule.span ℝ (Set.range (Fin.cons q₀ d')) =
        Submodule.span ℝ (Set.range (Fin.cons q₀ d)) := by
  classical
  obtain ⟨δ, hδ_pos, hball⟩ := isRelativelyOpen_iff_ball.mp hQ q₀ hq₀
  have hdecomp : ∀ i : Fin t, ∃ lam : ℝ, ∃ v ∈ vectorSpan ℝ Q, lam • q₀ + v = d i := fun i ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
      (span_eq_span_singleton_sup_vectorSpan hq₀ ▸ hdQ (Set.mem_range_self i))
    obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hu; exact ⟨lam, v, hv, huv⟩
  choose lam v hvQ hdv using hdecomp
  let M : ℝ := 1 + ∑ i : Fin t, ‖v i‖
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let ε : ℝ := δ / (2 * M)
  have hε_pos : 0 < ε := div_pos hδ_pos (mul_pos two_pos hM_pos)
  let d' : Fin t → E := fun i ↦ ε • v i
  refine ⟨d', fun i ↦ ?_, ?_, ?_⟩
  · have hleM : ‖v i‖ ≤ M :=
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_univ i)).trans
        (by dsimp [M]; linarith)
    have hnorm : ‖d' i‖ < δ := by
      dsimp [d']; rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      calc ε * ‖v i‖ ≤ ε * M := mul_le_mul_of_nonneg_left hleM hε_pos.le
        _ = δ / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
        _ < δ := half_lt_self hδ_pos
    refine hball ⟨by rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left], ?_⟩
    rw [affineSpan_eq_vadd_vectorSpan hq₀, Set.mem_vadd_set]
    exact ⟨d' i, (vectorSpan ℝ Q).smul_mem ε (hvQ i), by simp [vadd_eq_add]⟩
  · rw [Fintype.linearIndependent_iff]; intro α hsum
    rw [Fin.sum_univ_succ, Fin.cons_zero] at hsum
    let β : Fin (t + 1) → ℝ :=
      Fin.cons (α := fun _ ↦ ℝ) (α 0 - ∑ i : Fin t, (ε * α i.succ) * lam i) (fun i ↦ ε * α i.succ)
    have hsum' : ∑ j : Fin (t + 1), β j • (Fin.cons q₀ d : Fin (t + 1) → E) j = 0 := by
      rw [Fin.sum_univ_succ]; simp only [β, Fin.cons_zero, Fin.cons_succ]
      calc (α 0 - ∑ i : Fin t, (ε * α i.succ) * lam i) • q₀ + ∑ i : Fin t, (ε * α i.succ) • d i
          = α 0 • q₀ - (∑ i : Fin t, (ε * α i.succ) * lam i) • q₀ +
              ∑ i : Fin t, (ε * α i.succ) • (lam i • q₀ + v i) := by simp_rw [sub_smul, hdv]
        _ = α 0 • q₀ + ∑ i : Fin t, α i.succ • d' i := by
            simp only [smul_add, Finset.sum_add_distrib, Finset.sum_smul, smul_smul, d']
            have hcomm : ∑ i : Fin t, (ε * α i.succ) • v i = ∑ i : Fin t, (α i.succ * ε) • v i :=
              Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
            rw [← hcomm]; abel
        _ = 0 := by simpa [Fin.cons_succ] using hsum
    have hβ := Fintype.linearIndependent_iff.mp hdli β hsum'
    have hsucc : ∀ i : Fin t, α i.succ = 0 := fun i ↦ by
      have hi := hβ i.succ; simp only [β, Fin.cons_succ, mul_eq_zero, hε_pos.ne', false_or] at hi
      exact hi
    have hzero : α 0 = 0 := by
      have h0 := hβ 0
      simpa only [β, Fin.cons_zero, hsucc, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]
        using h0
    exact Fin.cases hzero hsucc
  · apply le_antisymm <;> rw [Submodule.span_le] <;> intro x hx <;> obtain ⟨j, rfl⟩ := hx
    · refine Fin.cases (Submodule.subset_span ⟨0, rfl⟩) (fun i ↦ ?_) j
      change d' i ∈ Submodule.span ℝ (Set.range (Fin.cons q₀ d))
      dsimp [d']; rw [eq_sub_of_add_eq' (hdv i)]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)))
    · refine Fin.cases (Submodule.subset_span ⟨0, rfl⟩) (fun i ↦ ?_) j
      have hvi_eq : v i = ε⁻¹ • d' i := by simp [d', inv_smul_smul₀ hε_pos.ne']
      change d i ∈ Submodule.span ℝ (Set.range (Fin.cons q₀ d')); rw [← hdv i, hvi_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩))

omit [FiniteDimensional ℝ E] in
/-- Finset version of `exists_relOpen_finset_span_eq` producing `D' ⊆ Q` of exact cardinality
`t + 1` with the same span as `Fin.cons q₀ d`. -/
theorem exists_relOpen_finset_of_linearIndependent {Q : Set E} (hQ : IsRelativelyOpen Q)
    {q₀ : E} (hq₀ : q₀ ∈ Q) {t : ℕ} {d : Fin t → E}
    (hdQ : Set.range d ⊆ (Submodule.span ℝ Q : Set E))
    (hdli : LinearIndependent ℝ (Fin.cons q₀ d)) :
    ∃ D' : Finset E, (D' : Set E) ⊆ Q ∧ D'.card = t + 1 ∧
      Submodule.span ℝ (D' : Set E) = Submodule.span ℝ (Set.range (Fin.cons q₀ d)) := by
  classical
  obtain ⟨d', hd'Q, hd'li, hd'span⟩ := exists_relOpen_finset_span_eq hQ hq₀ hdQ hdli
  let q' : Fin (t + 1) → E := Fin.cons q₀ (fun i ↦ q₀ + d' i)
  have hq'li : LinearIndependent ℝ q' := by
    rw [Fintype.linearIndependent_iff]; intro α hsum
    rw [Fin.sum_univ_succ] at hsum; simp only [q', Fin.cons_zero, Fin.cons_succ] at hsum
    let γ : Fin (t + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) (α 0 + ∑ i : Fin t, α i.succ)
      (fun i ↦ α i.succ)
    have hsum' : ∑ j : Fin (t + 1), γ j • (Fin.cons q₀ d' : Fin (t + 1) → E) j = 0 := by
      rw [Fin.sum_univ_succ]; simp only [γ, Fin.cons_zero, Fin.cons_succ]
      calc (α 0 + ∑ i : Fin t, α i.succ) • q₀ + ∑ i : Fin t, α i.succ • d' i
          = α 0 • q₀ + ∑ i : Fin t, α i.succ • (q₀ + d' i) := by
            simp only [add_smul, smul_add, Finset.sum_add_distrib, Finset.sum_smul]; abel
        _ = 0 := hsum
    have hcoeff := Fintype.linearIndependent_iff.mp hd'li γ hsum'
    have hsucc : ∀ i : Fin t, α i.succ = 0 := fun i ↦ hcoeff i.succ
    have hzero : α 0 = 0 := by
      have h0 := hcoeff 0
      simpa only [γ, Fin.cons_zero, hsucc, Finset.sum_const_zero, add_zero] using h0
    exact Fin.cases hzero hsucc
  let D' : Finset E := Finset.univ.image q'
  refine ⟨D', ?_, ?_, ?_⟩
  · rintro _ hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact Fin.cases hq₀ hd'Q j
  · rw [Finset.card_image_of_injective _ hq'li.injective, Finset.card_fin]
  · rw [← hd'span, show (D' : Set E) = Set.range q' by ext x; simp [D']]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      exact Fin.cases (Submodule.subset_span ⟨0, rfl⟩) (fun i ↦ Submodule.add_mem _
        (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨i.succ, rfl⟩)) j
    · rintro _ ⟨j, rfl⟩
      refine Fin.cases (Submodule.subset_span ⟨0, rfl⟩) (fun i ↦ ?_) j
      have h1 : q₀ + d' i ∈ Submodule.span ℝ (Set.range q') := Submodule.subset_span ⟨i.succ, rfl⟩
      have h0 : q₀ ∈ Submodule.span ℝ (Set.range q') := Submodule.subset_span ⟨0, rfl⟩
      simpa using Submodule.sub_mem _ h1 h0

omit [FiniteDimensional ℝ E] in
/-- Finset version of `exists_relOpen_finset_span_eq` starting from a linearly independent finset
`D ⊆ Submodule.span ℝ Q` containing `q₀ ∈ Q`. -/
theorem exists_relOpen_finset_span_eq_of_finset {Q : Set E} (hQ : IsRelativelyOpen Q)
    {q₀ : E} (hq₀ : q₀ ∈ Q) {D : Finset E} (hDq₀ : q₀ ∈ D)
    (hDQ : (D : Set E) ⊆ (Submodule.span ℝ Q : Set E))
    (hDli : LinearIndepOn ℝ id (D : Set E)) :
    ∃ D' : Finset E, (D' : Set E) ⊆ Q ∧ D'.card = D.card ∧
      Submodule.span ℝ (D' : Set E) = Submodule.span ℝ (D : Set E) := by
  classical
  let D₀ : Finset E := D.erase q₀
  have hD₀_card : D₀.card + 1 = D.card := Finset.card_erase_add_one hDq₀
  let e : Fin D₀.card ≃ D₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe D₀)).symm
  let d : Fin D₀.card → E := fun i ↦ (e i).1
  let g : Fin (D₀.card + 1) → D :=
    Fin.cons ⟨q₀, hDq₀⟩ (fun i ↦ ⟨(e i).1, Finset.erase_subset q₀ D (e i).2⟩)
  have hg_inj : Function.Injective g := by
    intro a b hab
    refine Fin.cases (fun b hab ↦ ?_) (fun i b hab ↦ ?_) a b hab
    · refine Fin.cases (fun _ ↦ rfl) (fun j h ↦ False.elim ?_) b hab
      have hval : q₀ = (e j).1 := congrArg Subtype.val h
      have hj : (e j).1 ∈ D.erase q₀ := (e j).2
      rw [← hval] at hj; exact Finset.notMem_erase q₀ D hj
    · refine Fin.cases (fun h ↦ False.elim ?_) (fun j h ↦ ?_) b hab
      · have hval : (e i).1 = q₀ := congrArg Subtype.val h
        have hi : (e i).1 ∈ D.erase q₀ := (e i).2
        rw [hval] at hi; exact Finset.notMem_erase q₀ D hi
      · have hval : (e i).1 = (e j).1 := by simpa [g] using congrArg Subtype.val h
        exact congrArg Fin.succ (e.injective (Subtype.ext hval))
  have hdli : LinearIndependent ℝ (Fin.cons q₀ d) := by
    rw [show Fin.cons q₀ d = Subtype.val ∘ g by ext j; refine Fin.cases rfl (fun _ ↦ rfl) j]
    exact (hDli : LinearIndependent ℝ (Subtype.val : D → E)).comp g hg_inj
  have hcons_range : Set.range (Fin.cons q₀ d) = (D : Set E) := by
    ext x
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ Fin.cases hDq₀ (fun i ↦ Finset.erase_subset q₀ D (e i).2) j,
      fun hx ↦ ?_⟩
    by_cases hxq₀ : x = q₀
    · subst hxq₀; exact ⟨0, rfl⟩
    · exact ⟨(e.symm ⟨x, Finset.mem_erase.mpr ⟨hxq₀, hx⟩⟩).succ, by simp [d]⟩
  have hdQ : Set.range d ⊆ (Submodule.span ℝ Q : Set E) := by
    rintro _ ⟨i, rfl⟩; exact hDQ (Finset.erase_subset q₀ D (e i).2)
  obtain ⟨D', hD'Q, hD'card, hD'span⟩ :=
    exists_relOpen_finset_of_linearIndependent hQ hq₀ hdQ hdli
  refine ⟨D', hD'Q, by omega, ?_⟩
  rwa [hcons_range] at hD'span

/-- Counterexample showing that linear independence cannot be omitted from
`exists_relOpen_finset_span_eq_of_finset`: in `EuclideanSpace ℝ (Fin 2)`, the affine line
`Q = {x | x 0 = 1}` is relatively open, `D = {!₂[1, 0], !₂[2, 0]} ⊆ span ℝ Q` contains
`!₂[1, 0] ∈ Q` and has cardinality `2`, yet no 2-element subset of `Q` spans `ℝ ∙ !₂[1, 0]`. -/
theorem relOpen_lemma_unrepaired_counterexample :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2))) (D : Finset (EuclideanSpace ℝ (Fin 2))),
      IsRelativelyOpen Q ∧ ((D : Set (EuclideanSpace ℝ (Fin 2))) ∩ Q).Nonempty ∧
      (D : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (Submodule.span ℝ Q : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ ∃ D' : Finset (EuclideanSpace ℝ (Fin 2)),
        (D' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Q ∧ D'.card = D.card ∧
          Submodule.span ℝ (D' : Set (EuclideanSpace ℝ (Fin 2))) =
            Submodule.span ℝ (D : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 1}
  let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let q₁ : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let D : Finset (EuclideanSpace ℝ (Fin 2)) := {q₀, q₁}
  have hq₀Q : q₀ ∈ Q := by simp [Q, q₀]
  have hv0 : ∀ v ∈ vectorSpan ℝ Q, v 0 = 0 := fun v hv ↦ by
    rw [vectorSpan_def] at hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      change (a - b) 0 = 0; simp only [PiLp.sub_apply]; change a 0 - b 0 = 0; rw [ha, hb, sub_self]
    | zero => simp
    | add _ _ _ _ ha hb => simp [PiLp.add_apply, ha, hb]
    | smul _ _ _ ha => simp [PiLp.smul_apply, ha]
  have hQopen : IsRelativelyOpen Q := isRelativelyOpen_iff_ball.mpr fun x hx ↦
    ⟨1, zero_lt_one, fun y ⟨_, hyaff⟩ ↦ by
      rw [affineSpan_eq_vadd_vectorSpan hx, Set.mem_vadd_set] at hyaff
      obtain ⟨v, hv, rfl⟩ := hyaff
      change (x +ᵥ v) 0 = 1; rw [vadd_eq_add, PiLp.add_apply, hv0 v hv, add_zero]; exact hx⟩
  have hDcard : D.card = 2 := Finset.card_pair fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [q₀, q₁] at h0
  have hDQ : (D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (Submodule.span ℝ Q : Set _) := by
    rintro x hx; simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.subset_span hq₀Q
    · rw [show q₁ = (2 : ℝ) • q₀ by ext i; fin_cases i <;> simp [q₀, q₁]]
      exact Submodule.smul_mem _ 2 (Submodule.subset_span hq₀Q)
  refine ⟨Q, D, hQopen, ⟨q₀, by simp [D], hq₀Q⟩, hDQ, ?_⟩
  rintro ⟨D', hD'Q, hD'card, hD'span⟩
  obtain ⟨p₁, p₂, hpne, rfl⟩ := Finset.card_eq_two.mp (hD'card.trans hDcard)
  have hp₁Q : p₁ ∈ Q := hD'Q (by simp)
  have hp₂Q : p₂ ∈ Q := hD'Q (by simp)
  have hp1_ne : p₁ 1 ≠ p₂ 1 := fun h1 ↦ hpne (by
    ext i; fin_cases i <;> [exact hp₁Q.trans hp₂Q.symm; exact h1])
  have hmem_diff : p₂ - p₁ ∈ Submodule.span ℝ (D : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hD'span]
    exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have hspan_D : Submodule.span ℝ (D : Set (EuclideanSpace ℝ (Fin 2))) = ℝ ∙ q₀ := by
    refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span (by simp [D]))))
    simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.mem_span_singleton_self q₀
    · exact Submodule.mem_span_singleton.mpr ⟨2, by ext i; fin_cases i <;> simp [q₀, q₁]⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_D ▸ hmem_diff)
  have hc0 : (c • q₀) 0 = (p₂ - p₁) 0 := congrArg (fun x ↦ x 0) hc
  have hc1 : (c • q₀) 1 = (p₂ - p₁) 1 := congrArg (fun x ↦ x 1) hc
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at hc0 hc1
  have hq00 : q₀ 0 = 1 := by simp [q₀]
  have hq01 : q₀ 1 = 0 := by simp [q₀]
  rw [hq00, mul_one, hp₂Q, hp₁Q, sub_self] at hc0
  rw [hq01, hc0, mul_zero, eq_comm, sub_eq_zero] at hc1
  exact hp1_ne hc1.symm

private lemma linearIndependent_cons_of_starProjection_eq_zero (V : Submodule ℝ E)
    {q : E} (hq : q ≠ 0) (hqV : V.starProjection q = 0) {n : ℕ} {d : Fin n → E}
    (hd : LinearIndependent ℝ (fun i ↦ V.starProjection (d i))) :
    LinearIndependent ℝ (Fin.cons q d) := by
  rw [Fintype.linearIndependent_iff]; intro α hsum
  rw [Fin.sum_univ_succ, Fin.cons_zero] at hsum
  have hproj_sum := congrArg V.starProjection hsum
  rw [map_add, map_smul, hqV, smul_zero, zero_add, map_sum, map_zero] at hproj_sum
  simp only [Fin.cons_succ, map_smul] at hproj_sum
  have hsucc : ∀ i : Fin n, α i.succ = 0 := Fintype.linearIndependent_iff.mp hd _ hproj_sum
  have hzero : α 0 = 0 := by
    simp only [Fin.cons_succ, hsucc, zero_smul, Finset.sum_const_zero, add_zero, smul_eq_zero]
      at hsum
    exact hsum.resolve_right hq
  exact Fin.cases hzero hsucc

private lemma exists_relOpen_minimal_cover_branch_nonempty (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q)
    (hne : ((Q ∩ ((A ⊔ Vᗮ : Submodule ℝ E) : Set E)) \ (Vᗮ : Set E)).Nonempty) :
    ∃ D : Finset E, (D : Set E) ⊆ Q ∧ A ≤ Vᗮ ⊔ Submodule.span ℝ (D : Set E) ∧
      D.card = missingInfo A V := by
  classical
  obtain ⟨q, ⟨hqQ, hqAV⟩, hqnV⟩ := hne
  have hq_ne : q ≠ 0 := fun h ↦ hqnV (h ▸ Vᗮ.zero_mem)
  let B' : Submodule ℝ E := Vᗮ ⊔ (ℝ ∙ q)
  let V' : Submodule ℝ E := B'ᗮ
  have hV'orth : V'ᗮ = B' := Submodule.orthogonal_orthogonal B'
  have hfin_le : Module.finrank ℝ ↥(A ⊓ B') ≤ Module.finrank ℝ ↥(A ⊓ Vᗮ) + 1 :=
    (finrank_inf_sup_le A Vᗮ (ℝ ∙ q)).trans
      (by gcongr; simpa using (finrank_span_singleton hq_ne).le)
  have hfin_ge : Module.finrank ℝ ↥(A ⊓ Vᗮ) + 1 ≤ Module.finrank ℝ ↥(A ⊓ B') := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hqAV
    have ha_mem : a ∈ A ⊓ B' := ⟨ha, by
      rw [show a = q - b from eq_sub_of_add_eq hab]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self q))
        (Submodule.mem_sup_left hb)⟩
    have ha_not : a ∉ A ⊓ Vᗮ := fun ha_inf ↦ hqnV (hab ▸ Vᗮ.add_mem ha_inf.2 hb)
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_le_inf_left A le_sup_left)
      fun heq ↦ ha_not (heq ▸ ha_mem))
  have hfin_eq : Module.finrank ℝ ↥(A ⊓ B') = Module.finrank ℝ ↥(A ⊓ Vᗮ) + 1 :=
    le_antisymm hfin_le hfin_ge
  have hmiss_V' : missingInfo A V' + 1 = missingInfo A V := by
    have h1 := missingInfo_add_finrank_inf_orthogonal A V'
    have h2 := missingInfo_add_finrank_inf_orthogonal A V
    rw [hV'orth, hfin_eq] at h1; omega
  have hcov' : A ≤ V'ᗮ ⊔ Submodule.span ℝ Q :=
    hV'orth ▸ hcov.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  let D₀ := vecSpaceQuerySet A V' (Submodule.span ℝ Q) hcov'
  have hD₀_card : D₀.card = missingInfo A V' :=
    vecSpaceQuerySet_card_eq A V' (Submodule.span ℝ Q) hcov'
  let e : Fin D₀.card ≃ D₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe D₀)).symm
  let d : Fin D₀.card → E := fun i ↦ (e i).1
  have hcons_li : LinearIndependent ℝ (Fin.cons q d) :=
    linearIndependent_cons_of_starProjection_eq_zero V' hq_ne
      ((V'.starProjection_apply_eq_zero_iff).mpr
        (hV'orth ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self q)))
      (LinearIndependent.comp (vecSpaceQuerySet_linearIndepOn_proj A V' (Submodule.span ℝ Q)
        hcov' : LinearIndependent ℝ (fun x : D₀ ↦ V'.starProjection x.1)) e e.injective)
  have hdQ : Set.range d ⊆ (Submodule.span ℝ Q : Set E) := by
    rintro _ ⟨i, rfl⟩; exact vecSpaceQuerySet_subset A V' (Submodule.span ℝ Q) hcov' (e i).2
  obtain ⟨D', hD'Q, hD'card, hD'span⟩ :=
    exists_relOpen_finset_of_linearIndependent hQ hqQ hdQ hcons_li
  refine ⟨D', hD'Q, ?_, by omega⟩
  have hD₀_sub : (D₀ : Set E) ⊆ Submodule.span ℝ (D' : Set E) := fun x hx ↦ by
    rw [hD'span]; exact Submodule.subset_span ⟨(e.symm ⟨x, hx⟩).succ, by simp [d]⟩
  have hq_mem : q ∈ Submodule.span ℝ (D' : Set E) := by
    rw [hD'span]; exact Submodule.subset_span ⟨0, rfl⟩
  have hcov₀ := vecSpaceQuerySet_covers A V' (Submodule.span ℝ Q) hcov'
  rw [hV'orth] at hcov₀
  refine hcov₀.trans
    (sup_le (sup_le le_sup_left ?_) ((Submodule.span_le.mpr hD₀_sub).trans le_sup_right))
  rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.mem_sup_right hq_mem

private lemma exists_relOpen_minimal_cover_branch_empty (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q)
    (hpos : 0 < missingInfo A V)
    (hemp : ¬ ((Q ∩ ((A ⊔ Vᗮ : Submodule ℝ E) : Set E)) \ (Vᗮ : Set E)).Nonempty) :
    ∃ D : Finset E, (D : Set E) ⊆ Q ∧ A ≤ Vᗮ ⊔ Submodule.span ℝ (D : Set E) ∧
      D.card = missingInfo A V + 1 := by
  classical
  have hzero_not : (0 : E) ∉ Q := by
    intro h0Q
    obtain ⟨a, ha, hanV⟩ :=
      IsConcreteLE.not_le_iff_exists.mp ((missingInfo_pos_iff A V).mp hpos)
    obtain ⟨b, hb, s, hsQ, hbs⟩ := Submodule.mem_sup.mp (hcov ha)
    obtain ⟨δ, hδ_pos, hball⟩ := isRelativelyOpen_iff_ball.mp hQ 0 h0Q
    have hs_ne : s ≠ 0 := fun hs0 ↦ hanV (by rw [← hbs, hs0, add_zero]; exact hb)
    let ε : ℝ := δ / (2 * ‖s‖)
    have hε_pos : 0 < ε := div_pos hδ_pos (mul_pos two_pos (norm_pos_iff.mpr hs_ne))
    have hmem_Q : ε • s ∈ Q := by
      refine hball ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hε_pos.le,
          show δ / (2 * ‖s‖) * ‖s‖ = δ / 2 by field_simp [norm_ne_zero_iff.mpr hs_ne]]
        exact half_lt_self hδ_pos
      · have haff : (affineSpan ℝ Q : Set E) = (Submodule.span ℝ Q : Set E) := by
          rw [affineSpan_eq_vadd_vectorSpan h0Q, span_eq_span_singleton_sup_vectorSpan h0Q,
            Submodule.span_zero_singleton, bot_sup_eq]
          ext x; simp
        rw [haff]; exact Submodule.smul_mem _ ε hsQ
    have hmem_AV : ε • s ∈ A ⊔ Vᗮ := by
      rw [eq_sub_of_add_eq' hbs]
      exact Submodule.smul_mem _ ε (Submodule.sub_mem _ (Submodule.mem_sup_left ha)
        (Submodule.mem_sup_right hb))
    have hnot_V : ε • s ∉ Vᗮ := fun hmem ↦ hanV (by
      rw [← hbs]
      exact Vᗮ.add_mem hb (by simpa [inv_smul_smul₀ hε_pos.ne'] using Vᗮ.smul_mem ε⁻¹ hmem))
    exact hemp ⟨ε • s, ⟨hmem_Q, hmem_AV⟩, hnot_V⟩
  obtain ⟨q₀, hq₀Q⟩ := hQne
  have hq₀_ne : q₀ ≠ 0 := fun h ↦ hzero_not (h ▸ hq₀Q)
  let D₀ := vecSpaceQuerySet A V (Submodule.span ℝ Q) hcov
  have hD₀_card : D₀.card = missingInfo A V :=
    vecSpaceQuerySet_card_eq A V (Submodule.span ℝ Q) hcov
  let e : Fin D₀.card ≃ D₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe D₀)).symm
  let d : Fin D₀.card → E := fun i ↦ (e i).1
  have hcons_li : LinearIndependent ℝ (Fin.cons q₀ d) := by
    by_cases hq₀V : q₀ ∈ Vᗮ
    · exact linearIndependent_cons_of_starProjection_eq_zero V hq₀_ne
        ((V.starProjection_apply_eq_zero_iff).mpr hq₀V)
        (LinearIndependent.comp (vecSpaceQuerySet_linearIndepOn_proj A V (Submodule.span ℝ Q)
          hcov : LinearIndependent ℝ (fun x : D₀ ↦ V.starProjection x.1)) e e.injective)
    · rw [Fintype.linearIndependent_iff]; intro α hsum
      rw [Fin.sum_univ_succ, Fin.cons_zero] at hsum
      have hq₀_not_AV : q₀ ∉ A ⊔ Vᗮ := fun hAV ↦ hemp ⟨q₀, ⟨hq₀Q, hAV⟩, hq₀V⟩
      have hzero : α 0 = 0 := by
        by_contra hα0
        have hq₀_eq : q₀ = -(α 0)⁻¹ • ∑ i : Fin D₀.card, α i.succ • d i := by
          have h1 : α 0 • q₀ = -(∑ i : Fin D₀.card, α i.succ • d i) :=
            eq_neg_of_add_eq_zero_left hsum
          calc q₀ = (α 0)⁻¹ • (α 0 • q₀) := (inv_smul_smul₀ hα0 q₀).symm
            _ = -(α 0)⁻¹ • ∑ i : Fin D₀.card, α i.succ • d i := by rw [h1, smul_neg, neg_smul]
        exact hq₀_not_AV (hq₀_eq ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _
            (vecSpaceQuerySet_subset_sup_orthogonal A V (Submodule.span ℝ Q) hcov (e i).2)))
      have hsum' : ∑ i : Fin D₀.card, α i.succ • d i = 0 := by
        simpa [hzero, Fin.cons_succ] using hsum
      have hd_li : LinearIndependent ℝ d := LinearIndependent.comp
        (vecSpaceQuerySet_linearIndepOn A V (Submodule.span ℝ Q) hcov :
          LinearIndependent ℝ (fun x : D₀ ↦ x.1)) e e.injective
      exact Fin.cases hzero (Fintype.linearIndependent_iff.mp hd_li _ hsum')
  have hdQ : Set.range d ⊆ (Submodule.span ℝ Q : Set E) := by
    rintro _ ⟨i, rfl⟩; exact vecSpaceQuerySet_subset A V (Submodule.span ℝ Q) hcov (e i).2
  obtain ⟨D', hD'Q, hD'card, hD'span⟩ :=
    exists_relOpen_finset_of_linearIndependent hQ hq₀Q hdQ hcons_li
  refine ⟨D', hD'Q, ?_, by omega⟩
  refine (vecSpaceQuerySet_covers A V (Submodule.span ℝ Q) hcov).trans
    (sup_le le_sup_left (Submodule.span_le.mpr fun x hx ↦ Submodule.mem_sup_right ?_))
  rw [hD'span]
  exact Submodule.subset_span ⟨(e.symm ⟨x, hx⟩).succ, by simp [d]⟩

/-- Existence of a minimal sufficient finite subset `D ⊆ Q` covering `A` modulo `Vᗮ` for a
nonempty relatively open set `Q` with `A ≤ Vᗮ ⊔ Submodule.span ℝ Q`, realizing the exact
branch-wise cardinality `0`, `missingInfo A V`, or `missingInfo A V + 1`. -/
theorem exists_relOpen_minimal_cover (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q) :
    ∃ D : Finset E, (D : Set E) ⊆ Q ∧ A ≤ Vᗮ ⊔ Submodule.span ℝ (D : Set E) ∧
      (missingInfo A V = 0 → D.card = 0) ∧
      (0 < missingInfo A V →
        ((Q ∩ ((A ⊔ Vᗮ : Submodule ℝ E) : Set E)) \ (Vᗮ : Set E)).Nonempty →
          D.card = missingInfo A V) ∧
      (0 < missingInfo A V →
        ¬ ((Q ∩ ((A ⊔ Vᗮ : Submodule ℝ E) : Set E)) \ (Vᗮ : Set E)).Nonempty →
          D.card = missingInfo A V + 1) := by
  by_cases h0 : missingInfo A V = 0
  · refine ⟨∅, by simp, ((missingInfo_eq_zero_iff A V).mp h0).trans le_sup_left,
      fun _ ↦ rfl, fun h _ ↦ by omega, fun h _ ↦ by omega⟩
  · have hpos : 0 < missingInfo A V := Nat.pos_of_ne_zero h0
    by_cases hne : ((Q ∩ ((A ⊔ Vᗮ : Submodule ℝ E) : Set E)) \ (Vᗮ : Set E)).Nonempty
    · obtain ⟨D, hDQ, hDcov, hDcard⟩ :=
        exists_relOpen_minimal_cover_branch_nonempty A V hQ hcov hne
      exact ⟨D, hDQ, hDcov, fun h ↦ absurd h h0, fun _ _ ↦ hDcard, fun _ hc ↦ absurd hne hc⟩
    · obtain ⟨D, hDQ, hDcov, hDcard⟩ :=
        exists_relOpen_minimal_cover_branch_empty A V hQ hQne hcov hpos hne
      exact ⟨D, hDQ, hDcov, fun h ↦ absurd h h0, fun _ hc ↦ absurd hc hne, fun _ _ ↦ hDcard⟩

/-- Constructive minimal query cover inside a relatively open set `Q` for `A` modulo `Vᗮ`. -/
noncomputable def relOpenMinimalCover (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q) :
    Finset E := (exists_relOpen_minimal_cover A V hQ hQne hcov).choose

/-- Every element of `relOpenMinimalCover A V hQ hQne hcov` belongs to `Q`. -/
theorem relOpenMinimalCover_subset (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q) :
    (relOpenMinimalCover A V hQ hQne hcov : Set E) ⊆ Q :=
  (exists_relOpen_minimal_cover A V hQ hQne hcov).choose_spec.1

/-- `relOpenMinimalCover A V hQ hQne hcov` covers `A` modulo `Vᗮ`. -/
theorem relOpenMinimalCover_covers (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q) :
    A ≤ Vᗮ ⊔ Submodule.span ℝ (relOpenMinimalCover A V hQ hQne hcov : Set E) :=
  (exists_relOpen_minimal_cover A V hQ hQne hcov).choose_spec.2.1

/-- The cardinality of `relOpenMinimalCover` is `0` when `missingInfo A V = 0`. -/
theorem relOpenMinimalCover_card_eq_zero (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q)
    (h0 : missingInfo A V = 0) :
    (relOpenMinimalCover A V hQ hQne hcov).card = 0 :=
  (exists_relOpen_minimal_cover A V hQ hQne hcov).choose_spec.2.2.1 h0

/-- When `0 < missingInfo A V` and `(Q ∩ (A ⊔ Vᗮ)) \ Vᗮ` is nonempty, `relOpenMinimalCover` has
cardinality `missingInfo A V`. -/
theorem relOpenMinimalCover_card_eq_of_nonempty (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q)
    (hpos : 0 < missingInfo A V)
    (hne : ((Q ∩ ((A ⊔ Vᗮ : Submodule ℝ E) : Set E)) \ (Vᗮ : Set E)).Nonempty) :
    (relOpenMinimalCover A V hQ hQne hcov).card = missingInfo A V :=
  (exists_relOpen_minimal_cover A V hQ hQne hcov).choose_spec.2.2.2.1 hpos hne

/-- When `0 < missingInfo A V` and `(Q ∩ (A ⊔ Vᗮ)) \ Vᗮ` is empty, `relOpenMinimalCover` has
cardinality `missingInfo A V + 1`. -/
theorem relOpenMinimalCover_card_eq_add_one_of_empty (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q)
    (hpos : 0 < missingInfo A V)
    (hemp : ¬ ((Q ∩ ((A ⊔ Vᗮ : Submodule ℝ E) : Set E)) \ (Vᗮ : Set E)).Nonempty) :
    (relOpenMinimalCover A V hQ hQne hcov).card = missingInfo A V + 1 :=
  (exists_relOpen_minimal_cover A V hQ hQne hcov).choose_spec.2.2.2.2 hpos hemp

/-- **Exact cardinality dichotomy for relatively open query sets**: for any nonempty relatively
open query
set `Q` with `A ≤ Vᗮ ⊔ Submodule.span ℝ Q`, the minimal sufficient query set
`relOpenMinimalCover A V hQ hQne hcov` has cardinality equal to either `missingInfo A V` or
`missingInfo A V + 1`. -/
theorem relOpenMinimalCover_card_dichotomy (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q) :
    (relOpenMinimalCover A V hQ hQne hcov).card = missingInfo A V ∨
      (relOpenMinimalCover A V hQ hQne hcov).card = missingInfo A V + 1 := by
  by_cases h0 : missingInfo A V = 0
  · exact Or.inl ((relOpenMinimalCover_card_eq_zero A V hQ hQne hcov h0).trans h0.symm)
  · have hpos : 0 < missingInfo A V := Nat.pos_of_ne_zero h0
    by_cases hne : ((Q ∩ ((A ⊔ Vᗮ : Submodule ℝ E) : Set E)) \ (Vᗮ : Set E)).Nonempty
    · exact Or.inl (relOpenMinimalCover_card_eq_of_nonempty A V hQ hQne hcov hpos hne)
    · exact Or.inr (relOpenMinimalCover_card_eq_add_one_of_empty A V hQ hQne hcov hpos hne)

/-- **Covering bound for nonempty relatively open query sets**: for any relatively open set `Q`
that is
nonempty (`hQne : Q.Nonempty`) and satisfies `A ≤ Vᗮ ⊔ Submodule.span ℝ Q`, there exists a
finite subset `D ⊆ Q` with `A ≤ Vᗮ ⊔ Submodule.span ℝ (D : Set E)` and
`D.card ≤ missingInfo A V + 1`. -/
theorem exists_relOpen_covering_card_le_add_one (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q) :
    ∃ D : Finset E, (D : Set E) ⊆ Q ∧ A ≤ Vᗮ ⊔ Submodule.span ℝ (D : Set E) ∧
      D.card ≤ missingInfo A V + 1 := by
  refine ⟨relOpenMinimalCover A V hQ hQne hcov,
    relOpenMinimalCover_subset A V hQ hQne hcov,
    relOpenMinimalCover_covers A V hQ hQne hcov, ?_⟩
  by_cases h0 : missingInfo A V = 0
  · rw [relOpenMinimalCover_card_eq_zero A V hQ hQne hcov h0]; omega
  · have hpos : 0 < missingInfo A V := Nat.pos_of_ne_zero h0
    by_cases hne : ((Q ∩ ((A ⊔ Vᗮ : Submodule ℝ E) : Set E)) \ (Vᗮ : Set E)).Nonempty
    · rw [relOpenMinimalCover_card_eq_of_nonempty A V hQ hQne hcov hpos hne]; omega
    · rw [relOpenMinimalCover_card_eq_add_one_of_empty A V hQ hQne hcov hpos hne]

/-- **Optimality of `relOpenMinimalCover`**: every finite `D ⊆ Q` covering
`A` modulo `Vᗮ` has cardinality at least `(relOpenMinimalCover A V hQ hQne hcov).card`. -/
theorem relOpenMinimalCover_card_le (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q)
    {D : Finset E} (hDQ : (D : Set E) ⊆ Q) (hDcov : A ≤ Vᗮ ⊔ Submodule.span ℝ (D : Set E)) :
    (relOpenMinimalCover A V hQ hQne hcov).card ≤ D.card := by
  classical
  by_cases h0 : missingInfo A V = 0
  · rw [relOpenMinimalCover_card_eq_zero A V hQ hQne hcov h0]; exact Nat.zero_le _
  · have hpos : 0 < missingInfo A V := Nat.pos_of_ne_zero h0
    by_cases hne : ((Q ∩ ((A ⊔ Vᗮ : Submodule ℝ E) : Set E)) \ (Vᗮ : Set E)).Nonempty
    · rw [relOpenMinimalCover_card_eq_of_nonempty A V hQ hQne hcov hpos hne]
      exact missingInfo_le_card A V hDcov
    · rw [relOpenMinimalCover_card_eq_add_one_of_empty A V hQ hQne hcov hpos hne]
      by_contra hlt
      have hDcard : D.card = missingInfo A V :=
        le_antisymm (Nat.lt_succ_iff.mp (not_le.mp hlt)) (missingInfo_le_card A V hDcov)
      obtain ⟨q, hqD⟩ := Finset.card_pos.mp (hDcard ▸ hpos)
      let D₀ : Finset E := D.erase q
      have hD₀_card : D₀.card + 1 = D.card := Finset.card_erase_add_one hqD
      have hspan_eq : Submodule.span ℝ (D : Set E) = (ℝ ∙ q) ⊔ Submodule.span ℝ (D₀ : Set E) := by
        refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_)
          (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hqD)))
            (Submodule.span_mono (Finset.erase_subset q D)))
        by_cases hxq : x = q
        · rw [hxq]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self q)
        · exact Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_erase.mpr ⟨hxq, hx⟩))
      have hinf_eq : A ⊓ (Vᗮ ⊔ (ℝ ∙ q)) = A ⊓ Vᗮ := by
        refine le_antisymm ?_ (inf_le_inf_left A le_sup_left)
        rintro a ⟨ha, hab⟩; refine ⟨ha, ?_⟩
        obtain ⟨b, hb, u, hu, hbu⟩ := Submodule.mem_sup.mp hab
        obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hu
        by_cases hlam : lam = 0
        · simpa [← hbu, hlam] using hb
        · have hqAV : q ∈ A ⊔ Vᗮ := by
            have hq_eq : q = lam⁻¹ • a - lam⁻¹ • b := by
              calc q = lam⁻¹ • (lam • q) := (inv_smul_smul₀ hlam q).symm
                _ = lam⁻¹ • a - lam⁻¹ • b := by rw [eq_sub_of_add_eq' hbu, smul_sub]
            rw [hq_eq]
            exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left ha))
              (Submodule.smul_mem _ _ (Submodule.mem_sup_right hb))
          have hqV : q ∈ Vᗮ := by
            by_contra hqnV
            exact hne ⟨q, ⟨hDQ hqD, hqAV⟩, hqnV⟩
          rw [← hbu]; exact Vᗮ.add_mem hb (Vᗮ.smul_mem lam hqV)
      have hdim_le :
          Module.finrank ℝ ↥(A ⊓ (Vᗮ ⊔ Submodule.span ℝ (D : Set E))) < Module.finrank ℝ A := by
        calc Module.finrank ℝ ↥(A ⊓ (Vᗮ ⊔ Submodule.span ℝ (D : Set E)))
            = Module.finrank ℝ ↥(A ⊓ ((Vᗮ ⊔ (ℝ ∙ q)) ⊔ Submodule.span ℝ (D₀ : Set E))) := by
              rw [hspan_eq, sup_assoc]
          _ ≤ Module.finrank ℝ ↥(A ⊓ (Vᗮ ⊔ (ℝ ∙ q))) +
                Module.finrank ℝ ↥(Submodule.span ℝ (D₀ : Set E)) :=
              finrank_inf_sup_le A (Vᗮ ⊔ (ℝ ∙ q)) (Submodule.span ℝ (D₀ : Set E))
          _ ≤ Module.finrank ℝ ↥(A ⊓ Vᗮ) + D₀.card := by
              rw [hinf_eq]; exact Nat.add_le_add_left (finrank_span_finset_le_card D₀) _
          _ < Module.finrank ℝ ↥(A ⊓ Vᗮ) + missingInfo A V := by omega
          _ = Module.finrank ℝ A := by
              rw [add_comm]; exact missingInfo_add_finrank_inf_orthogonal A V
      rw [inf_eq_left.mpr hDcov] at hdim_le; exact lt_irrefl _ hdim_le

/-- Exact characterization of when a relatively open query set admits a cover of size
`missingInfo A V` versus `missingInfo A V + 1` (assuming `0 < missingInfo A V`). -/
theorem relOpen_minimal_card_iff (A V : Submodule ℝ E) {Q : Set E}
    (hQ : IsRelativelyOpen Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q)
    (hpos : 0 < missingInfo A V) :
    (∃ D : Finset E, (D : Set E) ⊆ Q ∧ A ≤ Vᗮ ⊔ Submodule.span ℝ (D : Set E) ∧
        D.card = missingInfo A V) ↔
      ((Q ∩ ((A ⊔ Vᗮ : Submodule ℝ E) : Set E)) \ (Vᗮ : Set E)).Nonempty := by
  refine ⟨fun ⟨D, hDQ, hDcov, hDcard⟩ ↦ by
    by_contra hne
    have hmin := relOpenMinimalCover_card_le A V hQ hQne hcov hDQ hDcov
    rw [relOpenMinimalCover_card_eq_add_one_of_empty A V hQ hQne hcov hpos hne] at hmin
    omega,
    fun hne ↦ ⟨relOpenMinimalCover A V hQ hQne hcov, relOpenMinimalCover_subset A V hQ hQne hcov,
      relOpenMinimalCover_covers A V hQ hQne hcov,
      relOpenMinimalCover_card_eq_of_nonempty A V hQ hQne hcov hpos hne⟩⟩

end RelOpenQuerySelection

/-! ### 6. Convex query sets (Section 4.2.2 and Appendix C.13) -/

section ConvexQuerySelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Every intrinsic interior of a set is relatively open. -/
theorem isRelativelyOpen_intrinsicInterior (Q : Set E) :
    IsRelativelyOpen (intrinsicInterior ℝ Q) := by
  intro x hx
  have hx' := hx
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hx' ⊢
  refine ⟨subset_affineSpan ℝ _ hx, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hx'.2] with y hy hy_int
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  exact ⟨affineSpan_mono ℝ intrinsicInterior_subset hy_int, hy⟩

/-- For any convex set `Q`, `Submodule.span ℝ (intrinsicInterior ℝ Q) = Submodule.span ℝ Q`. -/
theorem span_intrinsicInterior_eq {Q : Set E} (hQ : Convex ℝ Q) :
    Submodule.span ℝ (intrinsicInterior ℝ Q) = Submodule.span ℝ Q := by
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · simp
  refine le_antisymm (Submodule.span_mono intrinsicInterior_subset) (Submodule.span_le.mpr ?_)
  obtain ⟨q₀, hq₀⟩ := hQne.intrinsicInterior hQ
  intro q hq
  have hmid : ((2 : ℝ)⁻¹ • q₀ + (2 : ℝ)⁻¹ • q) ∈ intrinsicInterior ℝ Q :=
    hQ.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hq₀ (subset_intrinsicClosure hq) ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  have hq_eq : q = (2 : ℝ) • ((2 : ℝ)⁻¹ • q₀ + (2 : ℝ)⁻¹ • q) - q₀ := by
    rw [smul_add, smul_smul, smul_smul]; norm_num
  rw [hq_eq]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ 2 (Submodule.subset_span hmid))
    (Submodule.subset_span hq₀)

/-- **Covering bound for convex query sets**: for any nonempty convex set `Q` with
`A ≤ Vᗮ ⊔ Submodule.span ℝ Q`, there exists a finite `D ⊆ Q` with
`A ≤ Vᗮ ⊔ Submodule.span ℝ (D : Set E)` and `D.card ≤ missingInfo A V + 1`. -/
theorem convex_query_covering_card_le_add_one (A V : Submodule ℝ E) {Q : Set E}
    (hQ : Convex ℝ Q) (hQne : Q.Nonempty) (hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q) :
    ∃ D : Finset E, (D : Set E) ⊆ Q ∧ A ≤ Vᗮ ⊔ Submodule.span ℝ (D : Set E) ∧
      D.card ≤ missingInfo A V + 1 := by
  obtain ⟨D, hDint, hDcov, hDcard⟩ := exists_relOpen_covering_card_le_add_one A V
    (isRelativelyOpen_intrinsicInterior Q) (hQne.intrinsicInterior hQ)
    (by rwa [span_intrinsicInterior_eq hQ])
  exact ⟨D, hDint.trans intrinsicInterior_subset, hDcov, hDcard⟩

end ConvexQuerySelection

end Papers.arxiv_2602_15365
