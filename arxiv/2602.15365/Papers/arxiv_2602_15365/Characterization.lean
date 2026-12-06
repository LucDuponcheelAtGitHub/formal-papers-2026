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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2602_15365.Basic

/-!
# Geometric Characterizations of Sufficient Datasets

Geometric necessary and sufficient conditions for data sufficiency in linear optimization under
cost uncertainty:

1. **Subspace orthogonality helper**: equivalence between containment in `Cᗮ ⊔ F` and
   orthogonality against `C ⊓ Fᗮ` in finite-dimensional real inner-product spaces.
2. **Vector-space uncertainty characterization**: the three-way equivalence for linear-subspace
   uncertainty sets `C` on bounded standard-form polyhedra `stdPolyhedron A b`, together with
   the unbounded worst-case suboptimality gap when the subspace condition fails.
3. **General convex and relatively open uncertainty sets**: one-sided necessity (under relative
   openness), one-sided sufficiency (under convexity), and the combined geometric characterization
   in terms of `relevantExtremalDirs` for both dataset and tuple sufficiency.
4. **One vs. all optimal solutions**: for open convex uncertainty sets `C` on nonempty convex
   polytopes `X`, recovering a single optimal decision is equivalent to recovering the entire
   optimal solution set `optimalSet X c`.

## Source correspondence

Source: `OR_arxiv-4.tex` (`arXiv:2602.15365v1`).
- Vector-space uncertainty characterization (Section 3.1, Proposition 3, Appendix B.1):
  `submodule_le_orthogonal_sup_iff`, `set_subset_orthogonal_sup_iff`, `prop_suff_vectorspace_tfae`,
  `isSufficientDataset_iff_active_inter_ker_le_of_submodule`,
  `isSufficientTuple_iff_active_inter_ker_le_of_submodule`, `prop_suff_vectorspace_tuple_tfae`,
  `prop_suff_vectorspace_gap`, `prop_suff_vectorspace_gap_extremePoints`.
- Relatively open and convex characterization (Section 3.2, Theorem 1, and Remark 2, Appendix B.4):
  `isSufficientDataset_imp_relevantExtremalDirs_subset_of_isRelativelyOpen`,
  `isSufficientDataset_imp_relevantExtremalDirs_le_of_isRelativelyOpen`,
  `isSufficientDataset_of_relevantExtremalDirs_le_of_convex`,
  `isSufficientDataset_of_relevantExtremalDirs_subset_of_convex`,
  `isSufficientDataset_iff_relevantExtremalDirs_of_isRelativelyOpen_convex`,
  `isSufficientDataset_iff_span_relevantExtremalDirs_of_isRelativelyOpen_convex`,
  `isSufficientTuple_imp_relevantExtremalDirs_subset_of_isRelativelyOpen`,
  `isSufficientTuple_imp_relevantExtremalDirs_le_of_isRelativelyOpen`,
  `isSufficientTuple_of_relevantExtremalDirs_le_of_convex`,
  `isSufficientTuple_of_relevantExtremalDirs_subset_of_convex`,
  `isSufficientTuple_iff_relevantExtremalDirs_of_isRelativelyOpen_convex`,
  `isSufficientTuple_iff_span_relevantExtremalDirs_of_isRelativelyOpen_convex`.
- One vs. all optimal solutions (Section 2, Proposition 1, Appendix A.1):
  `isSufficientDataset_iff_exists_single_argmin`, `isSufficientTuple_iff_exists_single_argmin`,
  and the non-degenerate joint-hypothesis witness `exists_isSufficientDataset_witness`.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix Pointwise InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2602_15365

/-! ### 1. Subspace orthogonality equivalence -/

section OrthogonalityHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner-product space, `W ≤ Cᗮ ⊔ F` holds iff `W` is orthogonal
to `C ⊓ Fᗮ`. -/
theorem submodule_le_orthogonal_sup_iff (W C F : Submodule ℝ E) :
    W ≤ Cᗮ ⊔ F ↔ ∀ w ∈ W, ∀ c ∈ C ⊓ Fᗮ, ⟪w, c⟫_ℝ = 0 := by
  have horth : (C ⊓ Fᗮ)ᗮ = Cᗮ ⊔ F := by
    have h1 : (Cᗮ ⊔ F)ᗮ = C ⊓ Fᗮ := by
      rw [← Submodule.inf_orthogonal, Submodule.orthogonal_orthogonal]
    rw [← h1, Submodule.orthogonal_orthogonal]
  constructor
  · intro hle w hw c hc
    have hw' : w ∈ (C ⊓ Fᗮ)ᗮ := horth ▸ hle hw
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal (C ⊓ Fᗮ) w).mp hw' c hc
  · intro hperp
    rw [← horth]
    intro w hw
    exact (Submodule.mem_orthogonal (C ⊓ Fᗮ) w).mpr fun c hc ↦ by
      rw [real_inner_comm]
      exact hperp w hw c hc

/-- Set-level version of `submodule_le_orthogonal_sup_iff`: `S ⊆ ((Cᗮ ⊔ F : Submodule ℝ E) : Set E)`
iff every element of `S` is orthogonal to `C ⊓ Fᗮ`. -/
theorem set_subset_orthogonal_sup_iff (S : Set E) (C F : Submodule ℝ E) :
    S ⊆ ((Cᗮ ⊔ F : Submodule ℝ E) : Set E) ↔ ∀ w ∈ S, ∀ c ∈ C ⊓ Fᗮ, ⟪w, c⟫_ℝ = 0 := by
  rw [← Submodule.span_le, submodule_le_orthogonal_sup_iff]
  constructor
  · intro h w hw c hc
    exact h w (Submodule.subset_span hw) c hc
  · intro h w hw c hc
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx c hc
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul r x _ hx => rw [real_inner_smul_left, hx, mul_zero]

end OrthogonalityHelper

/-! ### 2. Vector-space uncertainty characterization (Proposition 3) -/

section VectorSpaceCharacterization

/-- Three-way characterization of dataset sufficiency for a vector-space uncertainty set `C` on a
nonempty bounded standard-form polyhedron `stdPolyhedron A b`:
- `D` is sufficient for `(stdPolyhedron A b, C)`.
- `activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A ≤ Cᗮ ⊔ Submodule.span ℝ D`.
- There exists `c ∈ C` such that every `c' ∈ C` sharing its projection onto `Submodule.span ℝ D`
  has the same optimal solution set as `c`. -/
theorem prop_suff_vectorspace_tfae {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    (hXne : (stdPolyhedron A b).Nonempty) (hbdd : Bornology.IsBounded (stdPolyhedron A b))
    (C : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    List.TFAE
      [ IsSufficientDataset (stdPolyhedron A b) (C : Set _) D,
        activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A ≤ Cᗮ ⊔ Submodule.span ℝ D,
        ∃ c ∈ C, ∀ c' ∈ C,
          (Submodule.span ℝ D).starProjection c = (Submodule.span ℝ D).starProjection c' →
            optimalSet (stdPolyhedron A b) c = optimalSet (stdPolyhedron A b) c' ] := by
  let X := stdPolyhedron A b
  let W := activeCoordSpan X ⊓ matKerSubmodule A
  let F := Submodule.span ℝ D
  tfae_have 1 → 3 := by
    intro hsuff
    refine ⟨0, C.zero_mem, fun c' hc' hproj ↦ ?_⟩
    exact (isSufficientDataset_iff_proj.mp hsuff) 0 C.zero_mem c' hc' hproj
  tfae_have 3 → 2 := by
    rintro ⟨c, hcC, huniq⟩
    rw [submodule_le_orthogonal_sup_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨w, hwW, u, huCF, hwu⟩ := hnot
    obtain ⟨xStar, hxStar⟩ := optimalSet_nonempty (isCompact_stdPolyhedron hbdd) hXne c
    have hex_dir : ∃ δ ∈ feasibleDirs X xStar, (C ⊓ Fᗮ).starProjection δ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have hsub : W ≤ (C ⊓ Fᗮ)ᗮ := by
        change activeCoordSpan X ⊓ matKerSubmodule A ≤ (C ⊓ Fᗮ)ᗮ
        rw [← feasibleDirs_span_eq hxStar.1, Submodule.span_le]
        intro δ hδ
        have hp : (C ⊓ Fᗮ).starProjection δ = 0 := hzero δ hδ
        have horth := Submodule.sub_starProjection_mem_orthogonal (K := C ⊓ Fᗮ) δ
        simpa [hp] using horth
      exact hwu (by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal (C ⊓ Fᗮ) w).mp (hsub hwW) u huCF)
    obtain ⟨δ, hδ_fd, hv_ne⟩ := hex_dir
    let v : EuclideanSpace ℝ (Fin d) := (C ⊓ Fᗮ).starProjection δ
    have hv_mem : v ∈ C ⊓ Fᗮ := Submodule.starProjection_apply_mem (C ⊓ Fᗮ) δ
    have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hv_inner : ⟪v, δ⟫_ℝ = ‖v‖ ^ 2 := by
      have horth := Submodule.starProjection_inner_eq_zero (K := C ⊓ Fᗮ) δ v hv_mem
      rw [inner_sub_left, sub_eq_zero] at horth
      rw [real_inner_comm, horth, real_inner_self_eq_norm_sq]
    obtain ⟨α, hα_pos, hα_mem⟩ := hδ_fd
    let M : ℝ := (|⟪c, δ⟫_ℝ| + 1) / ‖v‖ ^ 2
    let c' : EuclideanSpace ℝ (Fin d) := c - M • v
    have hc'C : c' ∈ C := C.sub_mem hcC (C.smul_mem M hv_mem.1)
    have hproj_eq : F.starProjection c = F.starProjection c' := by
      have hvF : F.starProjection v = 0 :=
        Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem F)
          (by simpa using hv_mem.2)
      simp [c', map_sub, map_smul, hvF]
    have hopt_eq : optimalSet X c = optimalSet X c' := huniq c' hc'C hproj_eq
    have hxStar' : xStar ∈ optimalSet X c' := hopt_eq ▸ hxStar
    have hle : ⟪c', xStar⟫_ℝ ≤ ⟪c', xStar + α • δ⟫_ℝ := hxStar'.2 (xStar + α • δ) hα_mem
    have hlt : ⟪c', xStar + α • δ⟫_ℝ < ⟪c', xStar⟫_ℝ := by
      have hdiff : ⟪c', xStar + α • δ⟫_ℝ - ⟪c', xStar⟫_ℝ = α * (⟪c, δ⟫_ℝ - M * ‖v‖ ^ 2) := by
        simp only [c', inner_add_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
          hv_inner]
        ring
      have hM : M * ‖v‖ ^ 2 = |⟪c, δ⟫_ℝ| + 1 := div_mul_cancel₀ _ hv_norm_pos.ne'
      have hneg : ⟪c, δ⟫_ℝ - M * ‖v‖ ^ 2 < 0 := by
        linarith [le_abs_self ⟪c, δ⟫_ℝ]
      linarith [mul_neg_of_pos_of_neg hα_pos hneg]
    linarith
  tfae_have 2 → 1 := by
    intro hle
    rw [submodule_le_orthogonal_sup_iff] at hle
    rw [isSufficientDataset_iff_proj]
    intro c hc c' hc' hproj
    have hdiff_mem : c - c' ∈ C ⊓ Fᗮ := by
      refine ⟨C.sub_mem hc hc', ?_⟩
      have hp : F.starProjection (c - c') = 0 := by rw [map_sub, hproj, sub_self]
      simpa [hp] using Submodule.sub_starProjection_mem_orthogonal (K := F) (c - c')
    have hconst : ∀ x ∈ X, ∀ y ∈ X, ⟪c, x⟫_ℝ - ⟪c', x⟫_ℝ = ⟪c, y⟫_ℝ - ⟪c', y⟫_ℝ := by
      intro x hx y hy
      have hxy : x - y ∈ W := sub_mem_activeCoordSpan_inf_matKerSubmodule hx hy
      have h0 : ⟪x - y, c - c'⟫_ℝ = 0 := hle (x - y) hxy (c - c') hdiff_mem
      rw [inner_sub_left, inner_sub_right, inner_sub_right] at h0
      linarith [real_inner_comm x c, real_inner_comm x c', real_inner_comm y c,
        real_inner_comm y c']
    ext x
    simp only [mem_optimalSet_iff]
    refine and_congr_right fun hx ↦ forall₂_congr fun y hy ↦ ?_
    have heq := hconst x hx y hy
    constructor <;> intro h <;> linarith
  tfae_finish

/-- Dataset sufficiency characterization for subspace uncertainty:
equivalence between dataset sufficiency and active-kernel subspace containment. -/
theorem isSufficientDataset_iff_active_inter_ker_le_of_submodule {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    (hXne : (stdPolyhedron A b).Nonempty) (hbdd : Bornology.IsBounded (stdPolyhedron A b))
    (C : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (D : Set (EuclideanSpace ℝ (Fin d))) :
    IsSufficientDataset (stdPolyhedron A b) (C : Set _) D ↔
      activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A ≤ Cᗮ ⊔ Submodule.span ℝ D :=
  (prop_suff_vectorspace_tfae hXne hbdd C D).out 1 2

/-- Tuple sufficiency characterization for subspace uncertainty:
equivalence between finite query-tuple sufficiency and active-kernel subspace containment. -/
theorem isSufficientTuple_iff_active_inter_ker_le_of_submodule {m d N : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    (hXne : (stdPolyhedron A b).Nonempty) (hbdd : Bornology.IsBounded (stdPolyhedron A b))
    (C : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSufficientTuple (stdPolyhedron A b) (C : Set _) q ↔
      activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A ≤
        Cᗮ ⊔ Submodule.span ℝ (Set.range q) :=
  (isSufficientTuple_iff_isSufficientDataset_range q).trans
    (isSufficientDataset_iff_active_inter_ker_le_of_submodule hXne hbdd C (Set.range q))

/-- Three-way characterization of tuple sufficiency for a vector-space uncertainty set `C` on a
nonempty bounded standard-form polyhedron `stdPolyhedron A b`. -/
theorem prop_suff_vectorspace_tuple_tfae {m d N : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} (hXne : (stdPolyhedron A b).Nonempty)
    (hbdd : Bornology.IsBounded (stdPolyhedron A b))
    (C : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    List.TFAE
      [ IsSufficientTuple (stdPolyhedron A b) (C : Set _) q,
        activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A ≤
          Cᗮ ⊔ Submodule.span ℝ (Set.range q),
        ∃ c ∈ C, ∀ c' ∈ C,
          (Submodule.span ℝ (Set.range q)).starProjection c =
            (Submodule.span ℝ (Set.range q)).starProjection c' →
            optimalSet (stdPolyhedron A b) c = optimalSet (stdPolyhedron A b) c' ] := by
  have htfae := prop_suff_vectorspace_tfae hXne hbdd C (Set.range q)
  have h1 : IsSufficientDataset (stdPolyhedron A b) (C : Set _) (Set.range q) ↔
      activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A ≤
        Cᗮ ⊔ Submodule.span ℝ (Set.range q) :=
    htfae.out 1 2
  have h2 : (activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A ≤
      Cᗮ ⊔ Submodule.span ℝ (Set.range q)) ↔
      ∃ c ∈ C, ∀ c' ∈ C,
        (Submodule.span ℝ (Set.range q)).starProjection c =
          (Submodule.span ℝ (Set.range q)).starProjection c' →
          optimalSet (stdPolyhedron A b) c = optimalSet (stdPolyhedron A b) c' :=
    htfae.out 2 3
  tfae_have 1 ↔ 2 := (isSufficientTuple_iff_isSufficientDataset_range q).trans h1
  tfae_have 2 ↔ 3 := h2
  tfae_finish

/-- **Quantitative suboptimality gap**: when the subspace
condition `activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A ≤ Cᗮ ⊔ span (range q)` fails,
any estimator `xhat : (Fin N → ℝ) → E` valued in `stdPolyhedron A b` can incur an arbitrarily
large suboptimality gap `K`. -/
theorem prop_suff_vectorspace_gap {m d N : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    (hbdd : Bornology.IsBounded (stdPolyhedron A b))
    (C : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (q : Fin N → EuclideanSpace ℝ (Fin d))
    (hfail : ¬ (activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A ≤
      Cᗮ ⊔ Submodule.span ℝ (Set.range q)))
    (xhat : (Fin N → ℝ) → EuclideanSpace ℝ (Fin d))
    (hxhat : ∀ y, xhat y ∈ stdPolyhedron A b) (K : ℝ) :
    ∃ c ∈ C,
      K + sInf ((fun x ↦ ⟪c, x⟫_ℝ) '' stdPolyhedron A b) ≤
        ⟪c, xhat (fun i ↦ ⟪c, q i⟫_ℝ)⟫_ℝ := by
  let X := stdPolyhedron A b
  let F := Submodule.span ℝ (Set.range q)
  let x₀ := xhat (fun _ ↦ 0)
  have hx₀ : x₀ ∈ X := hxhat (fun _ ↦ 0)
  rw [submodule_le_orthogonal_sup_iff] at hfail
  push Not at hfail
  obtain ⟨w, hwW, u, huCF, hwu⟩ := hfail
  have hex_dir : ∃ δ ∈ feasibleDirs X x₀, (C ⊓ Fᗮ).starProjection δ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hsub : activeCoordSpan X ⊓ matKerSubmodule A ≤ (C ⊓ Fᗮ)ᗮ := by
      rw [← feasibleDirs_span_eq hx₀, Submodule.span_le]
      intro δ hδ
      have hp : (C ⊓ Fᗮ).starProjection δ = 0 := hzero δ hδ
      have horth := Submodule.sub_starProjection_mem_orthogonal (K := C ⊓ Fᗮ) δ
      simpa [hp] using horth
    exact hwu (by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal (C ⊓ Fᗮ) w).mp (hsub hwW) u huCF)
  obtain ⟨δ, hδ_fd, hv_ne⟩ := hex_dir
  let v : EuclideanSpace ℝ (Fin d) := (C ⊓ Fᗮ).starProjection δ
  have hv_mem : v ∈ C ⊓ Fᗮ := Submodule.starProjection_apply_mem (C ⊓ Fᗮ) δ
  have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hv_inner : ⟪v, δ⟫_ℝ = ‖v‖ ^ 2 := by
    have horth := Submodule.starProjection_inner_eq_zero (K := C ⊓ Fᗮ) δ v hv_mem
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [real_inner_comm, horth, real_inner_self_eq_norm_sq]
  obtain ⟨α, hα_pos, hα_mem⟩ := hδ_fd
  let M : ℝ := max K 0 / (α * ‖v‖ ^ 2)
  let c : EuclideanSpace ℝ (Fin d) := (-M) • v
  have hcC : c ∈ C := C.smul_mem (-M) hv_mem.1
  have hobs : (fun i ↦ ⟪c, q i⟫_ℝ) = fun _ ↦ 0 := by
    ext i
    have hqi : q i ∈ F := Submodule.subset_span (Set.mem_range_self i)
    have h0 : ⟪v, q i⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal F v).mp hv_mem.2 (q i) hqi
    simp [c, real_inner_smul_left, h0]
  have hxhat_eq : xhat (fun i ↦ ⟪c, q i⟫_ℝ) = x₀ := by rw [hobs]
  have hdiff : ⟪c, x₀⟫_ℝ - ⟪c, x₀ + α • δ⟫_ℝ = max K 0 := by
    have h1 : ⟪c, x₀⟫_ℝ - ⟪c, x₀ + α • δ⟫_ℝ = M * (α * ‖v‖ ^ 2) := by
      simp only [c, inner_add_right, real_inner_smul_right, real_inner_smul_left, hv_inner]
      ring
    rw [h1]
    exact div_mul_cancel₀ _ (mul_pos hα_pos hv_norm_pos).ne'
  obtain ⟨xStar, hxStar⟩ := optimalSet_nonempty (isCompact_stdPolyhedron hbdd) ⟨x₀, hx₀⟩ c
  have hsInf_eq : sInf ((fun x ↦ ⟪c, x⟫_ℝ) '' X) = ⟪c, xStar⟫_ℝ := by
    refine IsLeast.csInf_eq ⟨⟨xStar, hxStar.1, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hxStar.2 y hy
  refine ⟨c, hcC, ?_⟩
  rw [hxhat_eq, hsInf_eq]
  have hopt_le : ⟪c, xStar⟫_ℝ ≤ ⟪c, x₀ + α • δ⟫_ℝ := hxStar.2 (x₀ + α • δ) hα_mem
  linarith [le_max_left K 0]

/-- Corollary of `prop_suff_vectorspace_gap` for estimators valued in the extreme points
`(stdPolyhedron A b).extremePoints ℝ`. -/
theorem prop_suff_vectorspace_gap_extremePoints {m d N : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} (hbdd : Bornology.IsBounded (stdPolyhedron A b))
    (C : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (q : Fin N → EuclideanSpace ℝ (Fin d))
    (hfail : ¬ (activeCoordSpan (stdPolyhedron A b) ⊓ matKerSubmodule A ≤
      Cᗮ ⊔ Submodule.span ℝ (Set.range q)))
    (xhat : (Fin N → ℝ) → EuclideanSpace ℝ (Fin d))
    (hxhat : ∀ y, xhat y ∈ (stdPolyhedron A b).extremePoints ℝ) (K : ℝ) :
    ∃ c ∈ C,
      K + sInf ((fun x ↦ ⟪c, x⟫_ℝ) '' stdPolyhedron A b) ≤
        ⟪c, xhat (fun i ↦ ⟪c, q i⟫_ℝ)⟫_ℝ :=
  prop_suff_vectorspace_gap hbdd C q hfail xhat (fun y ↦ extremePoints_subset (hxhat y)) K

end VectorSpaceCharacterization

/-! ### 3. General convex and relatively open uncertainty sets (Theorem 1 & Remark 2) -/

section TheoremOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Necessary condition for dataset sufficiency**: if `C` is relatively open and `D` is
sufficient for `(X, C)`, then `relevantExtremalDirs X C` is contained in
`((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D : Submodule ℝ E)`. -/
theorem isSufficientDataset_imp_relevantExtremalDirs_subset_of_isRelativelyOpen
    {X C D : Set E} (hX : Convex.IsPolytope X) (hC : IsRelativelyOpen C)
    (hsuff : IsSufficientDataset X C D) :
    relevantExtremalDirs X C ⊆
      (((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D : Submodule ℝ E) : Set E) := by
  let F := Submodule.span ℝ D
  rw [set_subset_orthogonal_sup_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨δ, hδ_rel, δ₀, hδ₀_mem, hinner_ne⟩ := hnot
  obtain ⟨δ₁, hδ₁_mem, hneg⟩ : ∃ δ₁ ∈ vectorSpan ℝ C ⊓ Fᗮ, ⟪δ₁, δ⟫_ℝ < 0 := by
    rcases lt_or_gt_of_ne hinner_ne with hlt | hgt
    · exact ⟨δ₀, hδ₀_mem, by simpa [real_inner_comm] using hlt⟩
    · refine ⟨-δ₀, (vectorSpan ℝ C ⊓ Fᗮ).neg_mem hδ₀_mem, ?_⟩
      simpa [inner_neg_left, real_inner_comm] using neg_lt_zero.mpr hgt
  have hδ₁_ne : δ₁ ≠ 0 := fun h0 ↦ by simp [h0] at hneg
  obtain ⟨x, hx, hδ_ext, v, hv_face, hvC⟩ := hδ_rel
  obtain ⟨ε, hε_pos, hball⟩ := isRelativelyOpen_iff_ball.mp hC v hvC
  let t : ℝ := ε / (2 * ‖δ₁‖)
  have ht_pos : 0 < t := div_pos hε_pos (mul_pos two_pos (norm_pos_iff.mpr hδ₁_ne))
  let v' : E := v + t • δ₁
  have hv'_ball : v' ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, dist_eq_norm,
      show v' - v = t • δ₁ from add_sub_cancel_left v (t • δ₁),
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖δ₁‖ = ε / 2 := by
      dsimp [t]; field_simp
    linarith
  have hv'_aff : v' ∈ (affineSpan ℝ C : Set E) := by
    rw [affineSpan_eq_vadd_vectorSpan hvC, Set.mem_vadd_set]
    exact ⟨t • δ₁, (vectorSpan ℝ C).smul_mem t hδ₁_mem.1, rfl⟩
  have hv'C : v' ∈ C := hball ⟨hv'_ball, hv'_aff⟩
  have hproj_eq : F.starProjection v = F.starProjection v' := by
    refine (starProjection_span_eq_iff D v v').mpr fun q hq ↦ ?_
    have hqF : q ∈ F := Submodule.subset_span hq
    have horth : ⟪δ₁, q⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal F δ₁).mp hδ₁_mem.2 q hqF
    simp [v', inner_add_left, real_inner_smul_left, horth]
  have hopt_eq : optimalSet X v = optimalSet X v' :=
    (isSufficientDataset_iff_proj.mp hsuff) v hvC v' hv'C hproj_eq
  have hv'δ : ⟪v', δ⟫_ℝ < 0 := by
    have hvδ : ⟪v, δ⟫_ℝ = 0 := hv_face.2
    rw [show ⟪v', δ⟫_ℝ = ⟪v, δ⟫_ℝ + t * ⟪δ₁, δ⟫_ℝ by
      simp [v', inner_add_left, real_inner_smul_left]]
    rw [hvδ, zero_add]
    exact mul_neg_of_pos_of_neg ht_pos hneg
  have hv'_nopt : v' ∉ optCone X x := by
    intro hmem
    have hge := (mem_optCone_iff_forall_extremalDirs hX hx).mp hmem δ hδ_ext
    linarith
  exact hv'_nopt (by simpa [mem_optCone_iff, ← hopt_eq] using hv_face.1)

/-- Span-inclusion form of
`isSufficientDataset_imp_relevantExtremalDirs_subset_of_isRelativelyOpen`. -/
theorem isSufficientDataset_imp_relevantExtremalDirs_le_of_isRelativelyOpen
    {X C D : Set E} (hX : Convex.IsPolytope X) (hC : IsRelativelyOpen C)
    (hsuff : IsSufficientDataset X C D) :
    Submodule.span ℝ (relevantExtremalDirs X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D :=
  Submodule.span_le.mpr
    (isSufficientDataset_imp_relevantExtremalDirs_subset_of_isRelativelyOpen hX hC hsuff)

private lemma exists_not_perp_relevantExtremalDir_of_optCone_diff {X C D : Set E}
    (hX : Convex.IsPolytope X) (hC : Convex ℝ C) {c₁ c₂ : E}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hproj : (Submodule.span ℝ D).starProjection c₁ = (Submodule.span ℝ D).starProjection c₂)
    {x : E} (hx : x ∈ X.extremePoints ℝ)
    (hc₁_opt : c₁ ∈ optCone X x) (hc₂_nopt : c₂ ∉ optCone X x) :
    ∃ δ ∈ relevantExtremalDirs X C, ∃ u ∈ vectorSpan ℝ C ⊓ (Submodule.span ℝ D)ᗮ, ⟪δ, u⟫_ℝ ≠ 0 := by
  classical
  let c_ : ℝ → E := fun α ↦ (1 - α) • c₁ + α • c₂
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ c_ ⁻¹' optCone X x
  have hc_cont : Continuous c_ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hS_cpt : IsCompact S :=
    isCompact_Icc.inter_right ((isClosed_optCone X x).preimage hc_cont)
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [c_] using hc₁_opt⟩
  obtain ⟨αStar, hαStarS, hαStar_max⟩ := hS_cpt.exists_isGreatest ⟨0, h0S⟩
  have hαStar_Icc : αStar ∈ Set.Icc (0 : ℝ) 1 := hαStarS.1
  have hcα_opt : c_ αStar ∈ optCone X x := hαStarS.2
  have hαStar_lt : αStar < 1 := by
    refine lt_of_le_of_ne hαStar_Icc.2 fun heq ↦ hc₂_nopt ?_
    simpa [c_, heq] using hcα_opt
  have hcα_C : c_ αStar ∈ C :=
    hC hc₁ hc₂ (sub_nonneg.mpr hαStar_Icc.2) hαStar_Icc.1 (sub_add_cancel 1 αStar)
  let P : Finset E := (extremalDirs_finite hX x).toFinset.filter (fun δ ↦ 0 < ⟪c_ αStar, δ⟫_ℝ)
  let M : ℝ := 2 + ∑ δ ∈ P, |⟪c₂ - c₁, δ⟫_ℝ| / ⟪c_ αStar, δ⟫_ℝ
  have hterm_nn : ∀ δ ∈ P, 0 ≤ |⟪c₂ - c₁, δ⟫_ℝ| / ⟪c_ αStar, δ⟫_ℝ := fun δ hδ ↦
    div_nonneg (abs_nonneg _) (Finset.mem_filter.mp hδ).2.le
  have hM_pos : 0 < M := by
    have hsum_nn := Finset.sum_nonneg hterm_nn
    linarith
  let ε : ℝ := min ((1 - αStar) / 2) M⁻¹
  have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr hαStar_lt)) (inv_pos.mpr hM_pos)
  have hε_lt : ε < 1 - αStar :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self (sub_pos.mpr hαStar_lt))
  have hc_step : ∀ t : ℝ, c_ (αStar + t) = c_ αStar + t • (c₂ - c₁) := fun t ↦ by
    simp only [c_, sub_smul, smul_sub, add_smul]
    abel
  have hP_pos : ∀ δ ∈ extremalDirs X x, 0 < ⟪c_ αStar, δ⟫_ℝ → 0 < ⟪c_ (αStar + ε), δ⟫_ℝ := by
    intro δ hδ_ext hδ_pos
    have hδP : δ ∈ P :=
      Finset.mem_filter.mpr ⟨(extremalDirs_finite hX x).mem_toFinset.mpr hδ_ext, hδ_pos⟩
    have hle_M : |⟪c₂ - c₁, δ⟫_ℝ| / ⟪c_ αStar, δ⟫_ℝ ≤ M - 2 := by
      have h1 := Finset.single_le_sum hterm_nn hδP
      dsimp [M]
      linarith
    have hlt_M : |⟪c₂ - c₁, δ⟫_ℝ| / ⟪c_ αStar, δ⟫_ℝ < M := by linarith
    have hmul_lt : ε * |⟪c₂ - c₁, δ⟫_ℝ| < ⟪c_ αStar, δ⟫_ℝ := by
      have h1 : ε * |⟪c₂ - c₁, δ⟫_ℝ| ≤ M⁻¹ * |⟪c₂ - c₁, δ⟫_ℝ| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      have h2 : M⁻¹ * |⟪c₂ - c₁, δ⟫_ℝ| < ⟪c_ αStar, δ⟫_ℝ := by
        rw [inv_mul_lt_iff₀ hM_pos]
        exact (div_lt_iff₀ hδ_pos).mp (by linarith)
      exact lt_of_le_of_lt h1 h2
    rw [hc_step, inner_add_left, real_inner_smul_left]
    have hneg : -(ε * ⟪c₂ - c₁, δ⟫_ℝ) ≤ ε * |⟪c₂ - c₁, δ⟫_ℝ| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hε_pos.le
    linarith
  have hnotin : c_ (αStar + ε) ∉ optCone X x := by
    intro hmem
    have hIcc : αStar + ε ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨add_nonneg hαStar_Icc.1 hε_pos.le, by linarith⟩
    have hle := hαStar_max ⟨hIcc, hmem⟩
    linarith
  have hex_neg : ∃ δ ∈ extremalDirs X x, ⟪c_ (αStar + ε), δ⟫_ℝ < 0 := by
    by_contra hall
    push Not at hall
    exact hnotin ((mem_optCone_iff_forall_extremalDirs hX hx).mpr hall)
  obtain ⟨δ, hδ_ext, hδ_neg⟩ := hex_neg
  have hδ_nonneg : 0 ≤ ⟪c_ αStar, δ⟫_ℝ :=
    (mem_optCone_iff_forall_extremalDirs hX hx).mp hcα_opt δ hδ_ext
  have hδ_zero : ⟪c_ αStar, δ⟫_ℝ = 0 := by
    refine le_antisymm ?_ hδ_nonneg
    by_contra hpos
    push Not at hpos
    linarith [hP_pos δ hδ_ext hpos]
  have hδ_rel : δ ∈ relevantExtremalDirs X C :=
    ⟨x, hx, hδ_ext, c_ αStar, ⟨hcα_opt, hδ_zero⟩, hcα_C⟩
  have hdiff_ne : ⟪δ, c₂ - c₁⟫_ℝ ≠ 0 := by
    rw [hc_step, inner_add_left, real_inner_smul_left, hδ_zero, zero_add] at hδ_neg
    have hneg : ⟪c₂ - c₁, δ⟫_ℝ < 0 := neg_of_mul_neg_right hδ_neg hε_pos.le
    rw [real_inner_comm]
    exact hneg.ne
  have hdiff_mem : c₂ - c₁ ∈ vectorSpan ℝ C ⊓ (Submodule.span ℝ D)ᗮ := by
    refine ⟨vsub_mem_vectorSpan ℝ hc₂ hc₁, ?_⟩
    have hp : (Submodule.span ℝ D).starProjection (c₂ - c₁) = 0 := by
      rw [map_sub, hproj, sub_self]
    simpa [hp] using Submodule.sub_starProjection_mem_orthogonal (K := Submodule.span ℝ D) (c₂ - c₁)
  exact ⟨δ, hδ_rel, c₂ - c₁, hdiff_mem, hdiff_ne⟩

/-- **Sufficient condition for dataset sufficiency**: if `X` is a convex polytope, `C` is convex,
and `Submodule.span ℝ (relevantExtremalDirs X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D`,
then `D` is sufficient for `(X, C)`. -/
theorem isSufficientDataset_of_relevantExtremalDirs_le_of_convex
    {X C D : Set E} (hX : Convex.IsPolytope X) (hC : Convex ℝ C)
    (hle : Submodule.span ℝ (relevantExtremalDirs X C) ≤
      (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D) :
    IsSufficientDataset X C D := by
  have hsub : relevantExtremalDirs X C ⊆
      (((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D : Submodule ℝ E) : Set E) :=
    Submodule.span_le.mp hle
  rw [set_subset_orthogonal_sup_iff] at hsub
  rw [isSufficientDataset_iff_proj]
  by_contra hnot
  push Not at hnot
  obtain ⟨c, hcC, c', hc'C, hproj, hopt_ne⟩ := hnot
  have hcones_ne : ¬ ∀ x ∈ X.extremePoints ℝ, (c ∈ optCone X x ↔ c' ∈ optCone X x) := by
    intro hcones
    exact hopt_ne ((cone_equivalence hX c c').mpr hcones)
  push Not at hcones_ne
  obtain ⟨x, hx, hiff⟩ := hcones_ne
  rcases hiff with ⟨hc_opt, hc'_nopt⟩ | ⟨hc_nopt, hc'_opt⟩
  · obtain ⟨δ, hδ, u, hu, hne⟩ :=
      exists_not_perp_relevantExtremalDir_of_optCone_diff hX hC hcC hc'C hproj hx hc_opt hc'_nopt
    exact hne (hsub δ hδ u hu)
  · obtain ⟨δ, hδ, u, hu, hne⟩ :=
      exists_not_perp_relevantExtremalDir_of_optCone_diff hX hC hc'C hcC hproj.symm hx hc'_opt
        hc_nopt
    exact hne (hsub δ hδ u hu)

/-- Set-inclusion form of `isSufficientDataset_of_relevantExtremalDirs_le_of_convex`. -/
theorem isSufficientDataset_of_relevantExtremalDirs_subset_of_convex
    {X C D : Set E} (hX : Convex.IsPolytope X) (hC : Convex ℝ C)
    (hsub : relevantExtremalDirs X C ⊆
      (((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D : Submodule ℝ E) : Set E)) :
    IsSufficientDataset X C D :=
  isSufficientDataset_of_relevantExtremalDirs_le_of_convex hX hC (Submodule.span_le.mpr hsub)

/-- **Dataset sufficiency characterization**:
for a convex polytope `X` and a relatively open convex uncertainty set `C`, a dataset `D` is
sufficient for `(X, C)` iff
`relevantExtremalDirs X C ⊆ ((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D : Submodule ℝ E)`. -/
theorem isSufficientDataset_iff_relevantExtremalDirs_of_isRelativelyOpen_convex
    {X C D : Set E} (hX : Convex.IsPolytope X) (hCopen : IsRelativelyOpen C)
    (hCconv : Convex ℝ C) :
    IsSufficientDataset X C D ↔
      relevantExtremalDirs X C ⊆
        (((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D : Submodule ℝ E) : Set E) :=
  ⟨isSufficientDataset_imp_relevantExtremalDirs_subset_of_isRelativelyOpen hX hCopen,
    isSufficientDataset_of_relevantExtremalDirs_subset_of_convex hX hCconv⟩

/-- **Dataset sufficiency characterization (span-inclusion form)**: for a convex polytope `X`
and a relatively
open convex uncertainty set `C`, `IsSufficientDataset X C D` iff
`Submodule.span ℝ (relevantExtremalDirs X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D`. -/
theorem isSufficientDataset_iff_span_relevantExtremalDirs_of_isRelativelyOpen_convex
    {X C D : Set E} (hX : Convex.IsPolytope X) (hCopen : IsRelativelyOpen C)
    (hCconv : Convex ℝ C) :
    IsSufficientDataset X C D ↔
      Submodule.span ℝ (relevantExtremalDirs X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D := by
  rw [Submodule.span_le]
  exact isSufficientDataset_iff_relevantExtremalDirs_of_isRelativelyOpen_convex hX hCopen hCconv

/-- **Necessary condition for tuple sufficiency**: if `C` is relatively open and `q` is a
sufficient query tuple for `(X, C)`, then `relevantExtremalDirs X C` is contained in
`((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q) : Submodule ℝ E)`. -/
theorem isSufficientTuple_imp_relevantExtremalDirs_subset_of_isRelativelyOpen
    {X C : Set E} (hX : Convex.IsPolytope X) (hC : IsRelativelyOpen C)
    {N : ℕ} {q : Fin N → E} (hsuff : IsSufficientTuple X C q) :
    relevantExtremalDirs X C ⊆
      (((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q) : Submodule ℝ E) : Set E) :=
  isSufficientDataset_imp_relevantExtremalDirs_subset_of_isRelativelyOpen hX hC
    ((isSufficientTuple_iff_isSufficientDataset_range q).mp hsuff)

/-- Span-inclusion form of
`isSufficientTuple_imp_relevantExtremalDirs_subset_of_isRelativelyOpen`. -/
theorem isSufficientTuple_imp_relevantExtremalDirs_le_of_isRelativelyOpen
    {X C : Set E} (hX : Convex.IsPolytope X) (hC : IsRelativelyOpen C)
    {N : ℕ} {q : Fin N → E} (hsuff : IsSufficientTuple X C q) :
    Submodule.span ℝ (relevantExtremalDirs X C) ≤
      (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q) :=
  Submodule.span_le.mpr
    (isSufficientTuple_imp_relevantExtremalDirs_subset_of_isRelativelyOpen hX hC hsuff)

/-- **Sufficient condition for tuple sufficiency**: if `X` is a convex polytope, `C` is convex,
and `Submodule.span ℝ (relevantExtremalDirs X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ
(Set.range q)`, then `q` is sufficient for `(X, C)`. -/
theorem isSufficientTuple_of_relevantExtremalDirs_le_of_convex
    {X C : Set E} (hX : Convex.IsPolytope X) (hC : Convex ℝ C)
    {N : ℕ} {q : Fin N → E}
    (hle : Submodule.span ℝ (relevantExtremalDirs X C) ≤
      (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q)) :
    IsSufficientTuple X C q :=
  (isSufficientTuple_iff_isSufficientDataset_range q).mpr
    (isSufficientDataset_of_relevantExtremalDirs_le_of_convex hX hC hle)

/-- Set-inclusion form of `isSufficientTuple_of_relevantExtremalDirs_le_of_convex`. -/
theorem isSufficientTuple_of_relevantExtremalDirs_subset_of_convex
    {X C : Set E} (hX : Convex.IsPolytope X) (hC : Convex ℝ C)
    {N : ℕ} {q : Fin N → E}
    (hsub : relevantExtremalDirs X C ⊆
      (((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q) : Submodule ℝ E) : Set E)) :
    IsSufficientTuple X C q :=
  isSufficientTuple_of_relevantExtremalDirs_le_of_convex hX hC (Submodule.span_le.mpr hsub)

/-- **Tuple sufficiency characterization**: for
a convex polytope `X` and a relatively open convex uncertainty set `C`, a finite query tuple
`q : Fin N → E` is sufficient for `(X, C)` iff
`relevantExtremalDirs X C ⊆ ((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q) : Submodule ℝ E)`.
-/
theorem isSufficientTuple_iff_relevantExtremalDirs_of_isRelativelyOpen_convex
    {X C : Set E} (hX : Convex.IsPolytope X) (hCopen : IsRelativelyOpen C)
    (hCconv : Convex ℝ C) {N : ℕ} (q : Fin N → E) :
    IsSufficientTuple X C q ↔
      relevantExtremalDirs X C ⊆
        (((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q) : Submodule ℝ E) : Set E) :=
  (isSufficientTuple_iff_isSufficientDataset_range q).trans
    (isSufficientDataset_iff_relevantExtremalDirs_of_isRelativelyOpen_convex hX hCopen hCconv)

/-- **Tuple sufficiency characterization (span-inclusion form)**: for a convex polytope `X` and
a relatively
open convex uncertainty set `C`, `IsSufficientTuple X C q` iff
`Submodule.span ℝ (relevantExtremalDirs X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ
(Set.range q)`. -/
theorem isSufficientTuple_iff_span_relevantExtremalDirs_of_isRelativelyOpen_convex
    {X C : Set E} (hX : Convex.IsPolytope X) (hCopen : IsRelativelyOpen C)
    (hCconv : Convex ℝ C) {N : ℕ} (q : Fin N → E) :
    IsSufficientTuple X C q ↔
      Submodule.span ℝ (relevantExtremalDirs X C) ≤
        (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q) :=
  (isSufficientTuple_iff_isSufficientDataset_range q).trans
    (isSufficientDataset_iff_span_relevantExtremalDirs_of_isRelativelyOpen_convex hX hCopen hCconv)

end TheoremOne

/-! ### 4. One vs. all optimal solutions (Proposition 1) -/

section EquivalenceArgmin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **One vs. All Optimal Solutions (`\label{prop:equivalence-argmin}`, dataset version)**: for a
nonempty convex polytope `X` and an open convex uncertainty set `C`, a dataset `D` is sufficient
iff there exists an estimator `xhat : (D → ℝ) → E` returning a single optimal solution in
`optimalSet X c` for every `c ∈ C`. -/
theorem isSufficientDataset_iff_exists_single_argmin
    {X C D : Set E} (hX : Convex.IsPolytope X) (hXne : X.Nonempty)
    (hCopen : IsOpen C) (hCconv : Convex ℝ C) :
    IsSufficientDataset X C D ↔
      ∃ xhat : (D → ℝ) → E,
        (∀ y, xhat y ∈ X) ∧ ∀ c ∈ C, xhat (fun q ↦ ⟪c, q.1⟫_ℝ) ∈ optimalSet X c := by
  classical
  let F := Submodule.span ℝ D
  constructor
  · rintro ⟨Xhat, hsub, hrec⟩
    let x₀ : E := hXne.some
    let xhat : (D → ℝ) → E := fun y ↦ if h : (Xhat y).Nonempty then h.some else x₀
    refine ⟨xhat, fun y ↦ ?_, fun c hc ↦ ?_⟩
    · dsimp [xhat]
      split_ifs with h
      · exact hsub y h.some_mem
      · exact hXne.some_mem
    · have hopt_ne : (optimalSet X c).Nonempty := optimalSet_nonempty hX.isCompact hXne c
      have hne : (Xhat (fun q ↦ ⟪c, q.1⟫_ℝ)).Nonempty := by
        rw [hrec c hc]
        exact hopt_ne
      dsimp [xhat]
      rw [dite_eq_left_of_eq_true (eq_true hne), ← hrec c hc]
      exact hne.some_mem
  · rintro ⟨xhat, _, hsingle⟩
    by_contra hnot
    have hfail : ¬ (relevantExtremalDirs X C ⊆
        (((vectorSpan ℝ C)ᗮ ⊔ F : Submodule ℝ E) : Set E)) := fun hsub ↦
      hnot (isSufficientDataset_of_relevantExtremalDirs_subset_of_convex hX hCconv hsub)
    rw [set_subset_orthogonal_sup_iff] at hfail
    push Not at hfail
    obtain ⟨δ, hδ_rel, u, huCF, hinner_ne⟩ := hfail
    obtain ⟨xStar, hxStar, hδ_ext, c, hc_face, hcC⟩ := hδ_rel
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hCopen c hcC
    obtain ⟨v, hv_opt, hv_pos⟩ := exists_unique_argmin hX hxStar
    let w : E := (vectorSpan ℝ C ⊓ Fᗮ).starProjection δ
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have horth := Submodule.sub_starProjection_mem_orthogonal (K := vectorSpan ℝ C ⊓ Fᗮ) δ
      rw [show (vectorSpan ℝ C ⊓ Fᗮ).starProjection δ = 0 from h0, sub_zero] at horth
      exact hinner_ne (by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal (vectorSpan ℝ C ⊓ Fᗮ) δ).mp horth u huCF)
    have hw_mem : w ∈ vectorSpan ℝ C ⊓ Fᗮ :=
      Submodule.starProjection_apply_mem (vectorSpan ℝ C ⊓ Fᗮ) δ
    have hw_norm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hw_inner : ⟪w, δ⟫_ℝ = ‖w‖ ^ 2 := by
      have horth := Submodule.starProjection_inner_eq_zero (K := vectorSpan ℝ C ⊓ Fᗮ) δ w hw_mem
      rw [inner_sub_left, sub_eq_zero] at horth
      rw [real_inner_comm, horth, real_inner_self_eq_norm_sq]
    let η' : ℝ := ε / (4 * ‖w‖)
    have hη'_pos : 0 < η' := div_pos hε_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hw_ne))
    have hη'_norm : η' * ‖w‖ < ε / 2 := by
      have heq : η' * ‖w‖ = ε / 4 := by dsimp [η']; field_simp
      linarith
    have hvδ_pos : 0 < ⟪v, δ⟫_ℝ := hv_pos δ hδ_ext
    let η : ℝ := min (ε / (4 * (‖v‖ + 1))) (η' * ‖w‖ ^ 2 / (2 * ⟪v, δ⟫_ℝ))
    have hη_pos : 0 < η :=
      lt_min (div_pos hε_pos (by positivity))
        (div_pos (mul_pos hη'_pos hw_norm_pos) (mul_pos two_pos hvδ_pos))
    have hη_norm : η * ‖v‖ < ε / 2 := by
      have h1 : η * ‖v‖ ≤ (ε / (4 * (‖v‖ + 1))) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      have h2 : (ε / (4 * (‖v‖ + 1))) * ‖v‖ < ε / 4 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg v]
      linarith
    have hη_inner : η * ⟪v, δ⟫_ℝ < η' * ‖w‖ ^ 2 := by
      have h1 : η * ⟪v, δ⟫_ℝ ≤ (η' * ‖w‖ ^ 2 / (2 * ⟪v, δ⟫_ℝ)) * ⟪v, δ⟫_ℝ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hvδ_pos.le
      have h2 : (η' * ‖w‖ ^ 2 / (2 * ⟪v, δ⟫_ℝ)) * ⟪v, δ⟫_ℝ = η' * ‖w‖ ^ 2 / 2 := by
        field_simp
      linarith [mul_pos hη'_pos hw_norm_pos]
    let c₁ : E := c + η • v
    let c₂ : E := c + η • v - η' • w
    have hc₁_C : c₁ ∈ C := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, show c₁ - c = η • v from add_sub_cancel_left c (η • v),
        norm_smul, Real.norm_of_nonneg hη_pos.le]
      linarith
    have hc₂_C : c₂ ∈ C := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm,
        show c₂ - c = η • v - η' • w from by
          dsimp [c₂]; rw [add_sub_assoc, add_sub_cancel_left]]
      have htri : ‖η • v - η' • w‖ ≤ ‖η • v‖ + ‖η' • w‖ := norm_sub_le _ _
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hη_pos.le,
        Real.norm_of_nonneg hη'_pos.le] at htri
      linarith
    have hobs_eq : (fun q : D ↦ ⟪c₁, q.1⟫_ℝ) = fun q : D ↦ ⟪c₂, q.1⟫_ℝ := by
      ext q
      have hqF : q.1 ∈ F := Submodule.subset_span q.2
      have hwq : ⟪w, q.1⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal F w).mp hw_mem.2 q.1 hqF
      simp [c₁, c₂, inner_sub_left, real_inner_smul_left, hwq]
    have hx_c₁ : xhat (fun q : D ↦ ⟪c₁, q.1⟫_ℝ) ∈ optimalSet X c₁ := hsingle c₁ hc₁_C
    have hx_c₂ : xhat (fun q : D ↦ ⟪c₁, q.1⟫_ℝ) ∈ optimalSet X c₂ := by
      rw [hobs_eq]
      exact hsingle c₂ hc₂_C
    have hopt_c₁ : optimalSet X c₁ = {xStar} := by
      ext y
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hy
        have hyX : y ∈ X := hy.1
        have hle_c : ⟪c, xStar⟫_ℝ ≤ ⟪c, y⟫_ℝ := hc_face.1.2 y hyX
        have hle_c₁ : ⟪c₁, y⟫_ℝ ≤ ⟪c₁, xStar⟫_ℝ := hy.2 xStar (extremePoints_subset hxStar)
        have hv_le : ⟪v, y⟫_ℝ ≤ ⟪v, xStar⟫_ℝ := by
          have hadd : ⟪c, y⟫_ℝ + η * ⟪v, y⟫_ℝ ≤ ⟪c, xStar⟫_ℝ + η * ⟪v, xStar⟫_ℝ := by
            simpa [c₁, inner_add_left, real_inner_smul_left] using hle_c₁
          nlinarith
        have hy_v : y ∈ optimalSet X v := by
          refine ⟨hyX, fun z hz ↦ ?_⟩
          have hxStar_v : xStar ∈ optimalSet X v := by rw [hv_opt]; exact Set.mem_singleton xStar
          exact hv_le.trans (hxStar_v.2 z hz)
        rwa [hv_opt, Set.mem_singleton_iff] at hy_v
      · intro hy_eq
        subst y
        refine ⟨extremePoints_subset hxStar, fun y hyX ↦ ?_⟩
        have hle_c : ⟪c, xStar⟫_ℝ ≤ ⟪c, y⟫_ℝ := hc_face.1.2 y hyX
        have hxStar_v : xStar ∈ optimalSet X v := by rw [hv_opt]; exact Set.mem_singleton xStar
        have hle_v : ⟪v, xStar⟫_ℝ ≤ ⟪v, y⟫_ℝ := hxStar_v.2 y hyX
        simp only [c₁, inner_add_left, real_inner_smul_left]
        nlinarith
    have hx_eq : xhat (fun q : D ↦ ⟪c₁, q.1⟫_ℝ) = xStar := by
      rwa [hopt_c₁, Set.mem_singleton_iff] at hx_c₁
    rw [hx_eq] at hx_c₂
    obtain ⟨x', hx', _, _, hδ_eq⟩ := hδ_ext
    have hc₂_neg : ⟪c₂, δ⟫_ℝ < 0 := by
      have hcδ : ⟪c, δ⟫_ℝ = 0 := hc_face.2
      simp only [c₂, inner_sub_left, inner_add_left, real_inner_smul_left, hcδ, zero_add,
        hw_inner]
      linarith
    have hle : ⟪c₂, xStar⟫_ℝ ≤ ⟪c₂, x'⟫_ℝ := hx_c₂.2 x' (extremePoints_subset hx')
    have hdiff : ⟪c₂, x'⟫_ℝ - ⟪c₂, xStar⟫_ℝ = ⟪c₂, δ⟫_ℝ := by rw [hδ_eq, inner_sub_right]
    linarith

/-- **One vs. All Optimal Solutions (`\label{prop:equivalence-argmin}`, tuple version)**: for a
nonempty convex polytope `X`, an open convex uncertainty set `C`, and a finite query tuple
`q : Fin N → E`, `q` is sufficient iff there exists an estimator `xhat : (Fin N → ℝ) → E`
returning a single optimal solution in `optimalSet X c` for every `c ∈ C`. -/
theorem isSufficientTuple_iff_exists_single_argmin
    {X C : Set E} (hX : Convex.IsPolytope X) (hXne : X.Nonempty)
    (hCopen : IsOpen C) (hCconv : Convex ℝ C) {N : ℕ} (q : Fin N → E) :
    IsSufficientTuple X C q ↔
      ∃ xhat : (Fin N → ℝ) → E,
        (∀ y, xhat y ∈ X) ∧ ∀ c ∈ C, xhat (fun i ↦ ⟪c, q i⟫_ℝ) ∈ optimalSet X c := by
  classical
  rw [isSufficientTuple_iff_isSufficientDataset_range,
    isSufficientDataset_iff_exists_single_argmin hX hXne hCopen hCconv]
  constructor
  · rintro ⟨xhat, hxX, hopt⟩
    refine ⟨fun y ↦ xhat (fun z ↦ y (Classical.choose z.2)), fun _ ↦ hxX _, fun c hc ↦ ?_⟩
    convert hopt c hc using 2
    ext z
    exact congrArg (fun u ↦ ⟪c, u⟫_ℝ) (Classical.choose_spec z.2)
  · rintro ⟨xhat, hxX, hopt⟩
    refine ⟨fun f ↦ xhat (fun i ↦ f ⟨q i, Set.mem_range_self i⟩), fun _ ↦ hxX _, fun c hc ↦ ?_⟩
    simpa using hopt c hc

/-- Non-degenerate joint-hypothesis witness in `EuclideanSpace ℝ (Fin 2)` instantiating
`isSufficientDataset_iff_relevantExtremalDirs_of_isRelativelyOpen_convex` and
`isSufficientDataset_iff_exists_single_argmin` on the non-singleton segment
`X = segment ℝ 0 (EuclideanSpace.single 0 1)`, the open unit ball `C = Metric.ball 0 1`, and the
nonzero dataset `D = {EuclideanSpace.single 0 1}`. -/
theorem exists_isSufficientDataset_witness :
    ∃ (X C D : Set (EuclideanSpace ℝ (Fin 2))),
      Convex.IsPolytope X ∧ X.Nonempty ∧ (∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ ≠ x₂) ∧
      IsOpen C ∧ IsRelativelyOpen C ∧ Convex ℝ C ∧ C.Nonempty ∧
      D.Nonempty ∧ (∀ d ∈ D, d ≠ 0) ∧
      IsSufficientDataset X C D ∧
      (relevantExtremalDirs X C ⊆
        (((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D :
          Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∃ xhat : (D → ℝ) → EuclideanSpace ℝ (Fin 2),
        (∀ y, xhat y ∈ X) ∧ ∀ c ∈ C, xhat (fun q ↦ ⟪c, q.1⟫_ℝ) ∈ optimalSet X c) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let X : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ 0 e₀
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {e₀}
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 =
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 at h
    simp at h
  have hX : Convex.IsPolytope X := Convex.isPolytope_segment 0 e₀
  have hXne : X.Nonempty := ⟨0, left_mem_segment ℝ 0 e₀⟩
  have hXnontriv : ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ ≠ x₂ :=
    ⟨0, left_mem_segment ℝ 0 e₀, e₀, right_mem_segment ℝ 0 e₀, he₀_ne.symm⟩
  have hCopen : IsOpen C := Metric.isOpen_ball
  have hCrel : IsRelativelyOpen C := isRelativelyOpen_of_isOpen hCopen
  have hCconv : Convex ℝ C := convex_ball 0 1
  have hCne : C.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hDne : D.Nonempty := ⟨e₀, rfl⟩
  have hDnz : ∀ d ∈ D, d ≠ 0 := fun d hd ↦ by
    rw [Set.mem_singleton_iff.mp hd]
    exact he₀_ne
  have hX_sub_span : X ⊆ (Submodule.span ℝ D : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro x ⟨a, b, _, _, _, rfl⟩
    simp only [smul_zero, zero_add, SetLike.mem_coe]
    exact Submodule.smul_mem _ b (Submodule.subset_span rfl)
  have hdir_sub :
      relevantExtremalDirs X C ⊆
        (((vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D :
          Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro δ ⟨xStar, hxStar, ⟨x', hx', _, _, rfl⟩, _⟩
    have hxStar_span : xStar ∈ Submodule.span ℝ D := hX_sub_span (extremePoints_subset hxStar)
    have hx'_span : x' ∈ Submodule.span ℝ D := hX_sub_span (extremePoints_subset hx')
    exact Submodule.mem_sup_right (Submodule.sub_mem _ hx'_span hxStar_span)
  have hsuff : IsSufficientDataset X C D :=
    (isSufficientDataset_iff_relevantExtremalDirs_of_isRelativelyOpen_convex hX hCrel hCconv).mpr
      hdir_sub
  have hsingle :
      ∃ xhat : (D → ℝ) → EuclideanSpace ℝ (Fin 2),
        (∀ y, xhat y ∈ X) ∧ ∀ c ∈ C, xhat (fun q ↦ ⟪c, q.1⟫_ℝ) ∈ optimalSet X c :=
    (isSufficientDataset_iff_exists_single_argmin hX hXne hCopen hCconv).mp hsuff
  exact ⟨X, C, D, hX, hXne, hXnontriv, hCopen, hCrel, hCconv, hCne, hDne, hDnz, hsuff,
    hdir_sub, hsingle⟩

end EquivalenceArgmin

end Papers.arxiv_2602_15365
