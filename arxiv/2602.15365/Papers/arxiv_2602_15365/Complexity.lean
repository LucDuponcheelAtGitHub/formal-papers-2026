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

public import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_15365.ReachableSolutions

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Computational Complexity of the Space Coverage Problem

Formalizes Section 4.2 (Problem 1, Propositions 6–7), Appendix C.4, and Appendix C.6
(Lemma 8) of `arXiv:2602.15365v1` (`OR_arxiv-4.tex`) under standard Lean axioms:

1. **Sparse representation (Proposition 6, App. C.4)**:
   `exists_sufficientDataset_convexHull_iff_exists_mulVec`.
2. **Matrix decomposition & basis reduction (Lemma 8 & Proposition 7, App. C.6)**:
`exists_orthProj_mul_invertible`,
   `isSufficientDataset_convexHull_zero_submodule_iff`,
   `exists_sufficientDataset_basis_iff_exists_mulVec`.
3. **Encodings, witnesses & X3C $\mathrm{NP}$-hardness (Problem 1, Propositions 6–7)**:
   `SpaceCoverageInstance`, `BasisSpaceCoverageInstance`, `spaceCoverageLanguage_isNPHard`, and
   `basisSpaceCoverageLanguage_isNPHard`.
-/

@[expose] public section

namespace Papers.arxiv_2602_15365

open Set
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Sparse representation equivalence -/

section SparseRepresentation

private lemma mem_optimalSet_convexHull_zero_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v c x : E} (hx : x = 0 ∨ x = v)
    (h0 : ⟪c, x⟫_ℝ ≤ ⟪c, (0 : E)⟫_ℝ) (hv : ⟪c, x⟫_ℝ ≤ ⟪c, v⟫_ℝ) :
    x ∈ optimalSet (convexHull ℝ ({0, v} : Set E)) c := by
  refine ⟨subset_convexHull ℝ _ (by rcases hx with rfl | rfl <;> simp), fun y hy ↦
    convexHull_min (fun z hz ↦ ?_) ((convex_Ici ⟪c, x⟫_ℝ).linear_preimage (innerSL ℝ c).toLinearMap)
      hy⟩
  rcases hz with rfl | hz
  exacts [h0, by rw [Set.mem_singleton_iff.mp hz]; exact hv]

private lemma vectorSpan_reachableSols_convexHull_zero_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Submodule ℝ E} {y : E} (hy : y ∈ C) :
    vectorSpan ℝ (reachableSols (convexHull ℝ ({0, y} : Set E)) (C : Set E)) = ℝ ∙ y := by
  refine le_antisymm ?_ ?_
  · refine (vectorSpan_mono ℝ (reachableSols_subset _ _)).trans ?_
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
      vectorSpan_eq_span_vsub_base (Set.mem_insert (0 : E) _)]
    simp only [sub_zero, Set.image_id']
    refine Submodule.span_le.mpr ?_
    rintro z (rfl | hz)
    exacts [Submodule.zero_mem _,
      by rw [Set.mem_singleton_iff.mp hz]; exact Submodule.subset_span (by simp)]
  · rw [Submodule.span_singleton_le_iff_mem]
    have h0 : (0 : E) ∈ reachableSols (convexHull ℝ ({0, y} : Set E)) (C : Set E) :=
      mem_reachableSols_iff.mpr ⟨y, hy, mem_optimalSet_convexHull_zero_pair (Or.inl rfl) le_rfl
        (by rw [inner_zero_right]; exact real_inner_self_nonneg)⟩
    have hyr : y ∈ reachableSols (convexHull ℝ ({0, y} : Set E)) (C : Set E) :=
      mem_reachableSols_iff.mpr ⟨-y, C.neg_mem hy, mem_optimalSet_convexHull_zero_pair (Or.inr rfl)
        (by rw [inner_zero_right, inner_neg_left, neg_nonpos]; exact real_inner_self_nonneg)
        le_rfl⟩
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hyr h0

private lemma isPolytope_convexHull_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) : Convex.IsPolytope (convexHull ℝ ({x, y} : Set E)) := by
  classical
  exact ⟨{x, y}, by simp⟩

/-- For `X = convexHull ℝ {0, v}` and `C = Set.univ`, `vectorSpan ℝ (reachableSols X Set.univ)`
equals `ℝ ∙ v`. -/
theorem vectorSpan_reachableSols_convexHull_zero_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) :
    vectorSpan ℝ (reachableSols (convexHull ℝ ({0, v} : Set E)) Set.univ) = ℝ ∙ v := by
  simpa using vectorSpan_reachableSols_convexHull_zero_of_mem (Submodule.mem_top (x := v))

/-- For `X = convexHull ℝ {0, v}` and `C = Set.univ`, a dataset `D` is sufficient iff
`v ∈ Submodule.span ℝ D`. -/
theorem isSufficientDataset_convexHull_zero_univ_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) (D : Set E) :
    IsSufficientDataset (convexHull ℝ ({0, v} : Set E)) Set.univ D ↔ v ∈ Submodule.span ℝ D := by
  have hiff := isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex
    (isPolytope_convexHull_pair 0 v) (isRelativelyOpen_of_isOpen isOpen_univ) convex_univ (D := D)
  have htop : vectorSpan ℝ (Set.univ : Set E) = ⊤ := by
    rw [eq_top_iff]; intro x _
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (Set.mem_univ x) (Set.mem_univ (0 : E))
  rw [hiff, vectorSpan_reachableSols_convexHull_zero_pair v, htop, Submodule.top_orthogonal_eq_bot,
    bot_sup_eq, Submodule.span_singleton_le_iff_mem]

/-- The `j`-th column of `M : Matrix (Fin d) (Fin N) ℝ` as a vector in
`EuclideanSpace ℝ (Fin d)`. -/
def colVec {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (j : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ M i j)

/-- Definitional unfolding of `colVec`. -/
theorem colVec_def {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (j : Fin N) :
    colVec M j = WithLp.toLp 2 (fun i ↦ M i j) := rfl

/-- Coordinate access for `colVec`. -/
@[simp, grind =]
theorem colVec_apply {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (j : Fin N) (i : Fin d) :
    colVec M j i = M i j := rfl

/-- Matrix-vector product `M *ᵥ φ` expressed as a linear combination of the columns `colVec M j`.
-/
theorem toLp_mulVec_eq_sum_colVec {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (φ : Fin N → ℝ) :
    WithLp.toLp 2 (M *ᵥ φ) = ∑ j : Fin N, φ j • colVec M j := by
  ext i; change (M *ᵥ φ) i = (∑ j : Fin N, φ j • colVec M j).ofLp i
  rw [Matrix.mulVec, dotProduct, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, colVec_apply,
    mul_comm]

private lemma exists_sparse_coeff_of_mem_span {d N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [Module ℝ E] {col : Fin N → EuclideanSpace ℝ (Fin d)}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E) {D : Finset (EuclideanSpace ℝ (Fin d))}
    (hDQ : (D : Set _) ⊆ Set.range col) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ Submodule.span ℝ (D : Set _)) :
    ∃ φ : Fin N → ℝ, (Finset.univ.filter (fun j ↦ φ j ≠ 0)).card ≤ D.card ∧
      ∑ j : Fin N, φ j • L (col j) = L w := by
  classical
  obtain ⟨c, hcsum⟩ := Submodule.mem_span_finset'.mp hw
  choose idx hidx using fun q : D ↦ hDQ q.2
  let φ : Fin N → ℝ := fun j ↦ ∑ q ∈ D.attach.filter (fun q ↦ idx q = j), c q
  refine ⟨φ, (Finset.card_le_card (t := D.attach.image idx) fun j hj ↦ ?_).trans
    (Finset.card_image_le.trans (by simp)), ?_⟩
  · by_contra hnot
    have hempty : D.attach.filter (fun q ↦ idx q = j) = ∅ := Finset.filter_eq_empty_iff.mpr
      fun q _ heq ↦ hnot (Finset.mem_image.mpr ⟨q, Finset.mem_attach _ _, heq⟩)
    exact (Finset.mem_filter.mp hj).2 (by simp [φ, hempty])
  · calc ∑ j : Fin N, φ j • L (col j)
        = ∑ j : Fin N, ∑ q ∈ D.attach.filter (fun q ↦ idx q = j), c q • L q.1 :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul ..).trans <|
              Finset.sum_congr rfl fun q hq ↦ by rw [← (Finset.mem_filter.mp hq).2, hidx q]
      _ = ∑ q ∈ D.attach, c q • L q.1 := by rw [← Finset.sum_fiberwise_of_maps_to
            (s := D.attach) (t := (Finset.univ : Finset (Fin N))) (g := idx)
            (fun _ _ ↦ Finset.mem_univ _) (fun q ↦ c q • L q.1)]
      _ = L w := by rw [Finset.attach_eq_univ, ← hcsum, map_sum]; simp only [map_smul]

private lemma exists_finset_of_sparse_sum {d N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [Module ℝ E] {col : Fin N → EuclideanSpace ℝ (Fin d)}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E) {φ : Fin N → ℝ} {k : ℕ}
    (hφ : (Finset.univ.filter (fun j ↦ φ j ≠ 0)).card ≤ k) :
    ∃ D : Finset (EuclideanSpace ℝ (Fin d)), (D : Set _) ⊆ Set.range col ∧ D.card ≤ k ∧
      ∃ w ∈ Submodule.span ℝ (D : Set _), L w = ∑ j : Fin N, φ j • L (col j) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun j ↦ φ j ≠ 0)
  refine ⟨S.image col, fun x hx ↦ ?_, Finset.card_image_le.trans hφ, ∑ j ∈ S, φ j • col j,
    Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj))), ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact Set.mem_range_self j
  · rw [map_sum]; simp only [map_smul]
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
    rw [not_not.mp fun hne ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩), zero_smul]

/-- **Sparse representation equivalence (`\label{hardness result}` proof)**: sufficiency of a
`≤ k`-element subset of `colVec M` for `(convexHull ℝ {0, v}, Set.univ)` is equivalent to a
`≤ k`-sparse solution `M *ᵥ φ = v.ofLp`. -/
theorem exists_sufficientDataset_convexHull_iff_exists_mulVec {d N : ℕ}
    (M : Matrix (Fin d) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (∃ D : Finset (EuclideanSpace ℝ (Fin d)), (D : Set _) ⊆ Set.range (colVec M) ∧
        D.card ≤ k ∧ IsSufficientDataset (convexHull ℝ {0, v}) Set.univ (D : Set _)) ↔
      (∃ φ : Fin N → ℝ,
        (Finset.univ.filter (fun j ↦ φ j ≠ 0)).card ≤ k ∧ M *ᵥ φ = v.ofLp) := by
  constructor
  · rintro ⟨D, hDQ, hDcard, hDsuff⟩
    rw [isSufficientDataset_convexHull_zero_univ_iff] at hDsuff
    obtain ⟨φ, hφ, hsum⟩ := exists_sparse_coeff_of_mem_span LinearMap.id hDQ hDsuff
    exact ⟨φ, hφ.trans hDcard,
      congrArg WithLp.ofLp ((toLp_mulVec_eq_sum_colVec M φ).trans (by simpa using hsum))⟩
  · rintro ⟨φ, hφ, hmul⟩
    obtain ⟨D, hDQ, hDcard, w, hw, hsum⟩ := exists_finset_of_sparse_sum LinearMap.id hφ
    refine ⟨D, hDQ, hDcard, (isSufficientDataset_convexHull_zero_univ_iff v _).mpr ?_⟩
    have h1 : v = WithLp.toLp 2 (M *ᵥ φ) := by ext i; exact (congrFun hmul i).symm
    change w = ∑ j, φ j • colVec M j at hsum; rwa [h1, toLp_mulVec_eq_sum_colVec, ← hsum]

end SparseRepresentation

/-! ### 2. Appendix C.6 matrix decomposition and basis reduction identity -/

section BasisReduction

/-- **Orthogonal-projection matrix decomposition**: `H = P * M` with `IsUnit M` and
`P.toEuclideanLin` the orthogonal projection onto `LinearMap.range H.toEuclideanLin`. -/
theorem exists_orthProj_mul_invertible {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    ∃ P M : Matrix (Fin d) (Fin d) ℝ,
      H = P * M ∧ IsUnit M ∧
        P.toEuclideanLin = (LinearMap.range H.toEuclideanLin).starProjection.toLinearMap := by
  let E := EuclideanSpace ℝ (Fin d); let hLin : E →ₗ[ℝ] E := H.toEuclideanLin
  let V : Submodule ℝ E := LinearMap.range hLin; let K : Submodule ℝ E := LinearMap.ker hLin
  have hdim : Module.finrank ℝ K = Module.finrank ℝ Vᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal V
    have h2 := LinearMap.finrank_range_add_finrank_ker hLin
    change Module.finrank ℝ V + Module.finrank ℝ Vᗮ = Module.finrank ℝ E at h1
    change Module.finrank ℝ V + Module.finrank ℝ K = Module.finrank ℝ E at h2; omega
  let ψ : K ≃ₗ[ℝ] Vᗮ := LinearEquiv.ofFinrankEq K Vᗮ hdim
  let kProj : E →ₗ[ℝ] K := K.starProjection.toLinearMap.codRestrict K K.starProjection_apply_mem
  let g : E →ₗ[ℝ] E := hLin + Vᗮ.subtype ∘ₗ ψ.toLinearMap ∘ₗ kProj
  have hg_proj : V.starProjection.toLinearMap ∘ₗ g = hLin := LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.coe_subtype,
      LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, g, map_add,
      V.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self hLin x),
      V.starProjection_apply_eq_zero_iff.mpr (ψ (kProj x)).2, add_zero]
  have hg_inj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun x hx ↦ by
    have hx_hlin : hLin x = 0 := by
      simpa [LinearMap.comp_apply, hx] using (congrArg (fun f : E →ₗ[ℝ] E ↦ f x) hg_proj).symm
    have hkpx : kProj x = ⟨x, hx_hlin⟩ := Subtype.ext (K.starProjection_eq_self_iff.mpr hx_hlin)
    have hx_orth : ((ψ ⟨x, hx_hlin⟩ : Vᗮ) : E) = 0 := by
      have hg0 : hLin x + ((ψ (kProj x) : Vᗮ) : E) = 0 := hx
      rwa [hx_hlin, zero_add, hkpx] at hg0
    exact congrArg Subtype.val (ψ.injective ((Subtype.ext hx_orth).trans (map_zero ψ).symm))
  let gEquiv := LinearEquiv.ofBijective g ⟨hg_inj, LinearMap.injective_iff_surjective.mp hg_inj⟩
  let P := Matrix.toEuclideanLin.symm V.starProjection.toLinearMap
  let M := Matrix.toEuclideanLin.symm g
  let M' := Matrix.toEuclideanLin.symm gEquiv.symm.toLinearMap
  have hP : P.toEuclideanLin = V.starProjection.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hM : M.toEuclideanLin = g := Matrix.toEuclideanLin.apply_symm_apply _
  have hM' : M'.toEuclideanLin = gEquiv.symm.toLinearMap := Matrix.toEuclideanLin.apply_symm_apply _
  have hMM' : M * M' = 1 := Matrix.toEuclideanLin.injective <| by
    rw [Matrix.toLpLin_mul_same 2, hM, hM', Matrix.toLpLin_one 2]
    exact LinearMap.ext fun x ↦ gEquiv.apply_symm_apply x
  have hM'M : M' * M = 1 := Matrix.toEuclideanLin.injective <| by
    rw [Matrix.toLpLin_mul_same 2, hM', hM, Matrix.toLpLin_one 2]
    exact LinearMap.ext fun x ↦ gEquiv.symm_apply_apply x
  have hH : H = P * M := Matrix.toEuclideanLin.injective <| by
    rw [Matrix.toLpLin_mul_same 2, hP, hM]; exact hg_proj.symm
  exact ⟨P, M, hH, ⟨⟨M, M', hMM', hM'M⟩, rfl⟩, hP⟩

/-- If `M : Matrix (Fin d) (Fin d) ℝ` is invertible (`IsUnit M`), its columns `colVec M` are
linearly independent. -/
theorem linearIndependent_colVec_of_isUnit {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) : LinearIndependent ℝ (colVec M) := by
  rw [Fintype.linearIndependent_iff]; intro c hsum; obtain ⟨u, hu⟩ := hM
  have hmul : M *ᵥ c = 0 := congrArg WithLp.ofLp ((toLp_mulVec_eq_sum_colVec M c).trans hsum)
  have hc : c = 0 := by
    calc c = (↑u⁻¹ * M) *ᵥ c := by rw [← hu, Units.inv_mul, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  exact congrFun hc

/-- If `M : Matrix (Fin d) (Fin d) ℝ` is invertible (`IsUnit M`), its columns `colVec M` span
the entire space `EuclideanSpace ℝ (Fin d)`. -/
theorem span_range_colVec_of_isUnit {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M) :
    Submodule.span ℝ (Set.range (colVec M)) = ⊤ := by
  rw [eq_top_iff]; intro x _; obtain ⟨u, hu⟩ := hM; let φ : Fin d → ℝ := ↑u⁻¹ *ᵥ x.ofLp
  have hmul : M *ᵥ φ = x.ofLp := by
    rw [Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec]
  have hx : x = WithLp.toLp 2 (M *ᵥ φ) := by ext i; exact (congrFun hmul i).symm
  rw [hx, toLp_mulVec_eq_sum_colVec]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma vectorSpan_submodule_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Submodule ℝ E) : vectorSpan ℝ (C : Set E) = C := by
  rw [vectorSpan_eq_span_vsub_base C.zero_mem]; simp only [sub_zero, Set.image_id']
  exact Submodule.span_eq C

/-- Every submodule of a normed real vector space is relatively open. -/
theorem isRelativelyOpen_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Submodule ℝ E) : IsRelativelyOpen (C : Set E) := by
  rw [isRelativelyOpen_iff_ball]; intro x _; refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
  simpa [affineSpan_eq_vadd_vectorSpan C.zero_mem, vectorSpan_submodule_eq] using hy.2

/-- For a linear subspace `C : Submodule ℝ E` and `y ∈ C`,
`vectorSpan ℝ (reachableSols (convexHull ℝ {0, y}) (C : Set E))` equals `ℝ ∙ y`. -/
theorem vectorSpan_reachableSols_convexHull_zero_submodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : Submodule ℝ E) {y : E} (hy : y ∈ C) :
    vectorSpan ℝ (reachableSols (convexHull ℝ ({0, y} : Set E)) (C : Set E)) = ℝ ∙ y :=
  vectorSpan_reachableSols_convexHull_zero_of_mem hy

/-- For a linear subspace `C : Submodule ℝ E` and `y ∈ C`, a dataset `D` is sufficient for
`(convexHull ℝ {0, y}, C)` iff `y ∈ Cᗮ ⊔ Submodule.span ℝ D`. -/
theorem isSufficientDataset_convexHull_zero_submodule_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : Submodule ℝ E) {y : E} (hy : y ∈ C)
    (D : Set E) :
    IsSufficientDataset (convexHull ℝ ({0, y} : Set E)) (C : Set E) D ↔
      y ∈ Cᗮ ⊔ Submodule.span ℝ D := by
  have hiff := isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex
    (isPolytope_convexHull_pair 0 y) (isRelativelyOpen_submodule C) C.convex (D := D)
  rw [hiff, vectorSpan_reachableSols_convexHull_zero_submodule C hy, vectorSpan_submodule_eq,
    Submodule.span_singleton_le_iff_mem]

/-- **General basis reduction identity (`\label{prop: hardness Q basis}` proof)**: for
`H = P * M` with orthogonal projection `P` onto `R = LinearMap.range H.toEuclideanLin` and
`y ∈ R`, a `≤ k`-element sufficient subset of `colVec M` for `(convexHull ℝ {0, y}, R)` exists
iff a `≤ k`-sparse `φ` satisfies `H *ᵥ φ = y.ofLp`. -/
theorem exists_sufficientDataset_basis_iff_exists_mulVec {d : ℕ}
    {H P M : Matrix (Fin d) (Fin d) ℝ} (hH : H = P * M)
    (hP : P.toEuclideanLin = (LinearMap.range H.toEuclideanLin).starProjection.toLinearMap)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ LinearMap.range H.toEuclideanLin) (k : ℕ) :
    (∃ D : Finset (EuclideanSpace ℝ (Fin d)), (D : Set _) ⊆ Set.range (colVec M) ∧
        D.card ≤ k ∧
        IsSufficientDataset (convexHull ℝ {0, y})
          (LinearMap.range H.toEuclideanLin : Set _) (D : Set _)) ↔
      (∃ φ : Fin d → ℝ,
        (Finset.univ.filter (fun j ↦ φ j ≠ 0)).card ≤ k ∧ H *ᵥ φ = y.ofLp) := by
  let R := LinearMap.range H.toEuclideanLin
  have hproj_y : R.starProjection y = y := R.starProjection_eq_self_iff.mpr hy
  have hH_col : ∀ φ : Fin d → ℝ,
      WithLp.toLp 2 (H *ᵥ φ) = ∑ j : Fin d, φ j • R.starProjection (colVec M j) := fun φ ↦ by
    conv_lhs => rw [← Matrix.toLpLin_apply 2 2 H, hH, Matrix.toLpLin_mul_same 2,
      LinearMap.comp_apply, Matrix.toLpLin_apply 2 2 M, hP]
    change R.starProjection (WithLp.toLp 2 (M *ᵥ φ)) = _
    rw [toLp_mulVec_eq_sum_colVec, map_sum]; simp only [map_smul]
  constructor
  · rintro ⟨D, hDQ, hDcard, hDsuff⟩
    obtain ⟨u, hu, w, hw, huw⟩ :=
      Submodule.mem_sup.mp ((isSufficientDataset_convexHull_zero_submodule_iff R hy _).mp hDsuff)
    have hproj_w : R.starProjection w = y := by
      have h := congrArg R.starProjection huw
      rwa [map_add, R.starProjection_apply_eq_zero_iff.mpr hu, zero_add, hproj_y] at h
    obtain ⟨φ, hφ, hsum⟩ := exists_sparse_coeff_of_mem_span R.starProjection.toLinearMap hDQ hw
    exact ⟨φ, hφ.trans hDcard,
      congrArg WithLp.ofLp ((hH_col φ).trans (by simpa [hproj_w] using hsum))⟩
  · rintro ⟨φ, hφ, hmul⟩
    obtain ⟨D, hDQ, hDcard, w, hw, hsum⟩ :=
      exists_finset_of_sparse_sum R.starProjection.toLinearMap hφ
    refine ⟨D, hDQ, hDcard, (isSufficientDataset_convexHull_zero_submodule_iff R hy _).mpr ?_⟩
    have hproj_w : R.starProjection w = y := by
      have h1 : WithLp.toLp 2 (H *ᵥ φ) = y := by ext i; exact congrFun hmul i
      dsimp only [ContinuousLinearMap.coe_coe] at hsum
      change R.starProjection w = y; rw [hsum, ← hH_col, h1]
    have hker : y - w ∈ Rᗮ := by
      rw [← R.starProjection_apply_eq_zero_iff, map_sub, hproj_y, hproj_w, sub_self]
    exact (sub_add_cancel y w) ▸ Submodule.add_mem _ (Submodule.mem_sup_left hker)
      (Submodule.mem_sup_right hw)

end BasisReduction

/-! ### 3. Encodings, decision languages, and non-vacuity witnesses -/

section EncodingsAndLanguages

/-- Prefix-free signed unary encoding of `z : ℤ`. -/
def encodeSignedUnary (z : ℤ) : List Bool :=
  decide (z < 0) :: Computability.encodeUnaryNat z.natAbs

/-- Definitional unfolding of `encodeSignedUnary`. -/
theorem encodeSignedUnary_def (z : ℤ) :
    encodeSignedUnary z = decide (z < 0) :: Computability.encodeUnaryNat z.natAbs := rfl

private def decodeSignedUnary : List Bool → Option (ℤ × List Bool)
  | [] => none
  | neg :: bs =>
    (Computability.decodeUnaryNat bs).map fun p ↦ (if neg then -(p.1 : ℤ) else (p.1 : ℤ), p.2)

private lemma decodeSignedUnary_append (z : ℤ) (rest : List Bool) :
    decodeSignedUnary (encodeSignedUnary z ++ rest) = some (z, rest) := by
  rw [encodeSignedUnary_def, List.cons_append, decodeSignedUnary,
    Computability.decodeUnaryNat_encodeUnaryNat_append, Option.map_some]
  congr 1; refine Prod.ext ?_ rfl
  by_cases hz : z < 0
  · simp [hz, Int.ofNat_natAbs_of_nonpos hz.le]
  · simp [hz, Int.natAbs_of_nonneg (not_lt.mp hz)]

private def decodeSeqAux {α : Type*} (dec : List Bool → Option (α × List Bool)) :
    ℕ → List Bool → Option (List α × List Bool)
  | 0, bs => some ([], bs)
  | k + 1, bs => (dec bs).bind fun (x, r1) ↦
      (decodeSeqAux dec k r1).map fun (xs, r2) ↦ (x :: xs, r2)

private def decodeSeqUnary {α : Type*} (dec : List Bool → Option (α × List Bool))
    (bs : List Bool) : Option (List α × List Bool) :=
  (Computability.decodeUnaryNat bs).bind fun (k, rest) ↦ decodeSeqAux dec k rest

private lemma decodeSeqUnary_append {α : Type*} (enc : α → List Bool)
    (dec : List Bool → Option (α × List Bool))
    (h : ∀ x r, dec (enc x ++ r) = some (x, r)) (xs : List α) (rest : List Bool) :
    decodeSeqUnary dec ((Computability.encodeUnaryNat xs.length ++ xs.flatMap enc) ++ rest) =
      some (xs, rest) := by
  rw [List.append_assoc, decodeSeqUnary, Computability.decodeUnaryNat_encodeUnaryNat_append,
    Option.bind_some]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.length_cons, List.flatMap_cons, List.append_assoc,
      decodeSeqAux, h, Option.bind_some, ih, Option.map_some]

/-- Prefix-free unary encoding of `xs : List ℤ`. -/
def encodeIntListUnary (xs : List ℤ) : List Bool :=
  Computability.encodeUnaryNat xs.length ++ xs.flatMap encodeSignedUnary

/-- Definitional unfolding of `encodeIntListUnary`. -/
theorem encodeIntListUnary_def (xs : List ℤ) : encodeIntListUnary xs =
    Computability.encodeUnaryNat xs.length ++ xs.flatMap encodeSignedUnary := rfl

private lemma decodeIntListUnary_append (xs : List ℤ) (rest : List Bool) :
    decodeSeqUnary decodeSignedUnary (encodeIntListUnary xs ++ rest) = some (xs, rest) :=
  decodeSeqUnary_append encodeSignedUnary decodeSignedUnary decodeSignedUnary_append xs rest

/-- Prefix-free unary encoding of `ms : List (List ℤ)`. -/
def encodeIntMatrixUnary (ms : List (List ℤ)) : List Bool :=
  Computability.encodeUnaryNat ms.length ++ ms.flatMap encodeIntListUnary

/-- Definitional unfolding of `encodeIntMatrixUnary`. -/
theorem encodeIntMatrixUnary_def (ms : List (List ℤ)) : encodeIntMatrixUnary ms =
    Computability.encodeUnaryNat ms.length ++ ms.flatMap encodeIntListUnary := rfl

private lemma decodeIntMatrixUnary_append (ms : List (List ℤ)) (rest : List Bool) :
    decodeSeqUnary (decodeSeqUnary decodeSignedUnary) (encodeIntMatrixUnary ms ++ rest) =
      some (ms, rest) :=
  decodeSeqUnary_append encodeIntListUnary _ decodeIntListUnary_append ms rest

/-- Embeds `xs : List ℤ` (padded/truncated at `d`) into `EuclideanSpace ℝ (Fin d)`. -/
def listToEuclidean (d : ℕ) (xs : List ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (xs.getD i.1 0 : ℝ))

/-- Definitional unfolding of `listToEuclidean`. -/
theorem listToEuclidean_def (d : ℕ) (xs : List ℤ) :
    listToEuclidean d xs = WithLp.toLp 2 (fun i : Fin d ↦ (xs.getD i.1 0 : ℝ)) := rfl

/-- Coordinate access for `listToEuclidean`. -/
@[simp, grind =]
theorem listToEuclidean_apply (d : ℕ) (xs : List ℤ) (i : Fin d) :
    listToEuclidean d xs i = (xs.getD i.1 0 : ℝ) := rfl

/-- Decision instance for the space coverage problem
on the family `(X = conv{0, v}, C = ℝ^d, Q finite)` from `\label{hardness result}`. -/
@[ext] structure SpaceCoverageInstance where
  /-- Ambient dimension `d`. -/
  dim : ℕ
  /-- Finite list of available query vectors in `ℤ^dim ⊂ ℝ^dim`. -/
  queries : List (List ℤ)
  /-- Target direction `v ∈ ℤ^dim ⊂ ℝ^dim`. -/
  target : List ℤ
  /-- Query budget `k`. -/
  budget : ℕ
  deriving DecidableEq

/-- Finite set of query vectors in `EuclideanSpace ℝ (Fin inst.dim)`. -/
def SpaceCoverageInstance.querySet (inst : SpaceCoverageInstance) :
    Set (EuclideanSpace ℝ (Fin inst.dim)) :=
  Set.range (fun j : Fin inst.queries.length ↦ listToEuclidean inst.dim (inst.queries[j.1]'j.2))

/-- Definitional unfolding of `SpaceCoverageInstance.querySet`. -/
theorem SpaceCoverageInstance.querySet_def (inst : SpaceCoverageInstance) :
    inst.querySet = Set.range (fun j : Fin inst.queries.length ↦
      listToEuclidean inst.dim (inst.queries[j.1]'j.2)) := rfl

/-- Well-formedness of a `SpaceCoverageInstance`: matching lengths, nonzero target, and
the space-coverage precondition `v ∈ Submodule.span ℝ Q`. -/
def SpaceCoverageInstance.IsWellFormed (inst : SpaceCoverageInstance) : Prop :=
  inst.target.length = inst.dim ∧ (∀ q ∈ inst.queries, q.length = inst.dim) ∧
    listToEuclidean inst.dim inst.target ≠ 0 ∧
    listToEuclidean inst.dim inst.target ∈ Submodule.span ℝ inst.querySet

/-- Definitional unfolding of `SpaceCoverageInstance.IsWellFormed`. -/
theorem SpaceCoverageInstance.isWellFormed_def (inst : SpaceCoverageInstance) :
    inst.IsWellFormed = (inst.target.length = inst.dim ∧
      (∀ q ∈ inst.queries, q.length = inst.dim) ∧ listToEuclidean inst.dim inst.target ≠ 0 ∧
      listToEuclidean inst.dim inst.target ∈ Submodule.span ℝ inst.querySet) := rfl

/-- Equivalence characterization of `SpaceCoverageInstance.IsWellFormed`. -/
@[simp, grind =]
theorem SpaceCoverageInstance.isWellFormed_iff {inst : SpaceCoverageInstance} :
    inst.IsWellFormed ↔ inst.target.length = inst.dim ∧
      (∀ q ∈ inst.queries, q.length = inst.dim) ∧ listToEuclidean inst.dim inst.target ≠ 0 ∧
      listToEuclidean inst.dim inst.target ∈ Submodule.span ℝ inst.querySet := Iff.rfl

/-- Prefix-free unary bit-string encoding of `SpaceCoverageInstance`. -/
def encodeSpaceCoverage (inst : SpaceCoverageInstance) : List Bool :=
  Computability.encodeUnaryNat inst.dim ++ encodeIntMatrixUnary inst.queries ++
    encodeIntListUnary inst.target ++ Computability.encodeUnaryNat inst.budget

/-- Definitional unfolding of `encodeSpaceCoverage`. -/
theorem encodeSpaceCoverage_def (inst : SpaceCoverageInstance) :
    encodeSpaceCoverage inst =
      Computability.encodeUnaryNat inst.dim ++ encodeIntMatrixUnary inst.queries ++
        encodeIntListUnary inst.target ++ Computability.encodeUnaryNat inst.budget := rfl

private def decodeSpaceCoverage (bs : List Bool) : Option SpaceCoverageInstance :=
  (Computability.decodeUnaryNat bs).bind fun (d, r1) ↦
  (decodeSeqUnary (decodeSeqUnary decodeSignedUnary) r1).bind fun (qs, r2) ↦
  (decodeSeqUnary decodeSignedUnary r2).bind fun (t, r3) ↦
  (Computability.decodeUnaryNat r3).bind fun (b, r4) ↦
  if r4 = [] then some ⟨d, qs, t, b⟩ else none

/-- `encodeSpaceCoverage` is injective. -/
theorem encodeSpaceCoverage_injective : Function.Injective encodeSpaceCoverage := by
  have hdec : ∀ inst, decodeSpaceCoverage (encodeSpaceCoverage inst) = some inst := fun inst ↦ by
    simp only [encodeSpaceCoverage_def, List.append_assoc, decodeSpaceCoverage,
      Computability.decodeUnaryNat_encodeUnaryNat_append, Option.bind_some,
      decodeIntMatrixUnary_append, decodeIntListUnary_append]
    rw [← List.append_nil (Computability.encodeUnaryNat inst.budget),
      Computability.decodeUnaryNat_encodeUnaryNat_append]; rfl
  intro _ _ h; simpa [hdec] using congrArg decodeSpaceCoverage h

/-- Decision language for the space coverage problem on finite
query sets `Q ⊂ ℝ^d` and `C = Set.univ`. -/
def spaceCoverageLanguage : Set SpaceCoverageInstance :=
  {inst | inst.IsWellFormed ∧
    ∃ D : Finset (EuclideanSpace ℝ (Fin inst.dim)), (D : Set _) ⊆ inst.querySet ∧
      D.card ≤ inst.budget ∧
      IsSufficientDataset (convexHull ℝ {0, listToEuclidean inst.dim inst.target})
        Set.univ (D : Set _)}

/-- Definitional unfolding of `spaceCoverageLanguage`. -/
theorem spaceCoverageLanguage_def :
    spaceCoverageLanguage = {inst : SpaceCoverageInstance | inst.IsWellFormed ∧
      ∃ D : Finset (EuclideanSpace ℝ (Fin inst.dim)), (D : Set _) ⊆ inst.querySet ∧
        D.card ≤ inst.budget ∧
        IsSufficientDataset (convexHull ℝ {0, listToEuclidean inst.dim inst.target})
          Set.univ (D : Set _)} := rfl

/-- Membership characterization for `spaceCoverageLanguage`. -/
@[simp, grind =] theorem mem_spaceCoverageLanguage_iff {inst : SpaceCoverageInstance} :
    inst ∈ spaceCoverageLanguage ↔ inst.IsWellFormed ∧
      ∃ D : Finset (EuclideanSpace ℝ (Fin inst.dim)), (D : Set _) ⊆ inst.querySet ∧
        D.card ≤ inst.budget ∧
        IsSufficientDataset (convexHull ℝ {0, listToEuclidean inst.dim inst.target})
          Set.univ (D : Set _) := Iff.rfl

/-- Concrete positive witness for `spaceCoverageLanguage`. -/
def yesWitnessSpaceCoverage : SpaceCoverageInstance := ⟨1, [[1]], [1], 1⟩

/-- Concrete negative witness for `spaceCoverageLanguage` (well-formed, query set `{e₀, e₁}`
is sufficient for `[1, 1]` with two queries, but not within budget `1`). -/
def noWitnessSpaceCoverage : SpaceCoverageInstance := ⟨2, [[1, 0], [0, 1]], [1, 1], 1⟩

/-- `yesWitnessSpaceCoverage` belongs to `spaceCoverageLanguage`. -/
theorem yesWitnessSpaceCoverage_mem : yesWitnessSpaceCoverage ∈ spaceCoverageLanguage := by
  let v := listToEuclidean yesWitnessSpaceCoverage.dim yesWitnessSpaceCoverage.target
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 : v (0 : Fin 1) = 0 := by rw [h]; rfl
    simp [v, yesWitnessSpaceCoverage] at h0
  have hv_mem : v ∈ yesWitnessSpaceCoverage.querySet := ⟨(0 : Fin 1), rfl⟩
  refine ⟨⟨rfl, fun q hq ↦ (show q = [1] by simpa [yesWitnessSpaceCoverage] using hq) ▸ rfl,
    hv_ne, Submodule.subset_span hv_mem⟩, {v}, fun x hx ↦ ?_,
    by rw [Finset.card_singleton]; rfl, ?_⟩
  · rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hx) with rfl; exact hv_mem
  · rw [isSufficientDataset_convexHull_zero_univ_iff]
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self v))

/-- `noWitnessSpaceCoverage` is well-formed (`IsWellFormed`). -/
theorem noWitnessSpaceCoverage_isWellFormed : noWitnessSpaceCoverage.IsWellFormed := by
  have hv_ne : listToEuclidean noWitnessSpaceCoverage.dim noWitnessSpaceCoverage.target ≠ 0 :=
    fun h ↦ by
      have h0 : listToEuclidean noWitnessSpaceCoverage.dim noWitnessSpaceCoverage.target
          (0 : Fin 2) = 0 := by rw [h]; rfl
      simp [noWitnessSpaceCoverage] at h0
  have hv_eq : listToEuclidean noWitnessSpaceCoverage.dim noWitnessSpaceCoverage.target =
      listToEuclidean noWitnessSpaceCoverage.dim (noWitnessSpaceCoverage.queries[0]'(by decide)) +
      listToEuclidean noWitnessSpaceCoverage.dim (noWitnessSpaceCoverage.queries[1]'(by decide))
        := by
    ext i; change _ = (listToEuclidean _ _ + listToEuclidean _ _).ofLp i
    rw [WithLp.ofLp_add, Pi.add_apply]; fin_cases i <;> simp [noWitnessSpaceCoverage]
  refine ⟨rfl, fun q hq ↦ ?_, hv_ne, hv_eq ▸ Submodule.add_mem _
    (Submodule.subset_span ⟨⟨0, by decide⟩, rfl⟩) (Submodule.subset_span ⟨⟨1, by decide⟩, rfl⟩)⟩
  simp only [noWitnessSpaceCoverage, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rfl

/-- `noWitnessSpaceCoverage` does not belong to `spaceCoverageLanguage`. -/
theorem noWitnessSpaceCoverage_not_mem : noWitnessSpaceCoverage ∉ spaceCoverageLanguage := by
  rintro ⟨_, D, hDQ, hDcard, hDsuff⟩
  rw [isSufficientDataset_convexHull_zero_univ_iff] at hDsuff
  have hnz : ∀ k : Fin noWitnessSpaceCoverage.dim, ∃ q ∈ D, q k ≠ 0 := fun k ↦ by
    by_contra hk; push Not at hk
    have h0 : listToEuclidean noWitnessSpaceCoverage.dim noWitnessSpaceCoverage.target k = 0 :=
      Submodule.span_induction (p := fun z _ ↦ z k = 0) hk rfl
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hDsuff
    fin_cases k <;> simp [noWitnessSpaceCoverage] at h0
  obtain ⟨q₀, hq₀, hq₀0⟩ := hnz (0 : Fin 2); obtain ⟨q₁, hq₁, hq₁1⟩ := hnz (1 : Fin 2)
  have hne : q₀ ≠ q₁ := fun heq ↦ by
    obtain ⟨⟨j₁, hj₁lt⟩, hj₁⟩ := hDQ hq₁
    rcases (by simp [noWitnessSpaceCoverage] at hj₁lt; omega : j₁ = 0 ∨ j₁ = 1) with rfl | rfl
    · rw [← hj₁] at hq₁1; simp [noWitnessSpaceCoverage] at hq₁1
    · rw [← hj₁] at heq; rw [heq] at hq₀0; simp [noWitnessSpaceCoverage] at hq₀0
  have h2 := Finset.card_le_card
    (Finset.insert_subset_iff.mpr ⟨hq₀, Finset.singleton_subset_iff.mpr hq₁⟩)
  rw [Finset.card_pair hne] at h2; have hb : D.card ≤ 1 := hDcard; omega

/-- Non-vacuity: `spaceCoverageLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_spaceCoverageLanguage :
    ∃ x₁ x₂ : SpaceCoverageInstance,
      x₁ ∈ spaceCoverageLanguage ∧ x₂ ∉ spaceCoverageLanguage :=
  ⟨yesWitnessSpaceCoverage, noWitnessSpaceCoverage, yesWitnessSpaceCoverage_mem,
    noWitnessSpaceCoverage_not_mem⟩

/-- Decision instance for the space coverage problem when `Q` is a basis of `ℝ^d` and `C` is a
relatively open convex uncertainty subspace. -/
@[ext] structure BasisSpaceCoverageInstance where
  /-- Ambient dimension `d`. -/
  dim : ℕ
  /-- Columns of the query basis `Q` (`dim` vectors in `ℤ^dim ⊂ ℝ^dim`). -/
  basisCols : List (List ℤ)
  /-- Generating vectors of the uncertainty subspace `C`. -/
  cCols : List (List ℤ)
  /-- Target direction `v ∈ C \ {0}`. -/
  target : List ℤ
  /-- Query budget `k`. -/
  budget : ℕ
  deriving DecidableEq

/-- Indexed basis vector `basisVec inst j` in `EuclideanSpace ℝ (Fin inst.dim)`. -/
def BasisSpaceCoverageInstance.basisVec (inst : BasisSpaceCoverageInstance)
    (j : Fin inst.basisCols.length) : EuclideanSpace ℝ (Fin inst.dim) :=
  listToEuclidean inst.dim (inst.basisCols[j.1]'j.2)

/-- Definitional unfolding of `BasisSpaceCoverageInstance.basisVec`. -/
theorem BasisSpaceCoverageInstance.basisVec_def (inst : BasisSpaceCoverageInstance)
    (j : Fin inst.basisCols.length) :
    inst.basisVec j = listToEuclidean inst.dim (inst.basisCols[j.1]'j.2) := rfl

/-- Linear uncertainty subspace `C` spanned by `inst.cCols`. -/
def BasisSpaceCoverageInstance.uncertSubspace (inst : BasisSpaceCoverageInstance) :
    Submodule ℝ (EuclideanSpace ℝ (Fin inst.dim)) :=
  Submodule.span ℝ (Set.range fun j : Fin inst.cCols.length ↦
    listToEuclidean inst.dim (inst.cCols[j.1]'j.2))

/-- Definitional unfolding of `BasisSpaceCoverageInstance.uncertSubspace`. -/
theorem BasisSpaceCoverageInstance.uncertSubspace_def (inst : BasisSpaceCoverageInstance) :
    inst.uncertSubspace = Submodule.span ℝ (Set.range fun j : Fin inst.cCols.length ↦
      listToEuclidean inst.dim (inst.cCols[j.1]'j.2)) := rfl

/-- Every `inst.uncertSubspace` is relatively open and convex. -/
theorem basisSpaceCoverage_uncertSubspace_isRelativelyOpen_convex
    (inst : BasisSpaceCoverageInstance) :
    IsRelativelyOpen (inst.uncertSubspace : Set (EuclideanSpace ℝ (Fin inst.dim))) ∧
      Convex ℝ (inst.uncertSubspace : Set (EuclideanSpace ℝ (Fin inst.dim))) :=
  ⟨isRelativelyOpen_submodule inst.uncertSubspace, inst.uncertSubspace.convex⟩

/-- Well-formedness of a `BasisSpaceCoverageInstance`: consistent lengths, `inst.basisVec` is a
basis of `EuclideanSpace ℝ (Fin inst.dim)`, and the target vector lies in `C \ {0}`. -/
def BasisSpaceCoverageInstance.IsWellFormed (inst : BasisSpaceCoverageInstance) : Prop :=
  inst.basisCols.length = inst.dim ∧ (∀ q ∈ inst.basisCols, q.length = inst.dim) ∧
    (∀ c ∈ inst.cCols, c.length = inst.dim) ∧ inst.target.length = inst.dim ∧
    LinearIndependent ℝ inst.basisVec ∧ Submodule.span ℝ (Set.range inst.basisVec) = ⊤ ∧
    listToEuclidean inst.dim inst.target ≠ 0 ∧
    listToEuclidean inst.dim inst.target ∈ inst.uncertSubspace

/-- Definitional unfolding of `BasisSpaceCoverageInstance.IsWellFormed`. -/
theorem BasisSpaceCoverageInstance.isWellFormed_def (inst : BasisSpaceCoverageInstance) :
    inst.IsWellFormed = (inst.basisCols.length = inst.dim ∧
      (∀ q ∈ inst.basisCols, q.length = inst.dim) ∧ (∀ c ∈ inst.cCols, c.length = inst.dim) ∧
      inst.target.length = inst.dim ∧ LinearIndependent ℝ inst.basisVec ∧
      Submodule.span ℝ (Set.range inst.basisVec) = ⊤ ∧
      listToEuclidean inst.dim inst.target ≠ 0 ∧
      listToEuclidean inst.dim inst.target ∈ inst.uncertSubspace) := rfl

/-- Equivalence characterization of `BasisSpaceCoverageInstance.IsWellFormed`. -/
@[simp, grind =]
theorem BasisSpaceCoverageInstance.isWellFormed_iff {inst : BasisSpaceCoverageInstance} :
    inst.IsWellFormed ↔ inst.basisCols.length = inst.dim ∧
      (∀ q ∈ inst.basisCols, q.length = inst.dim) ∧ (∀ c ∈ inst.cCols, c.length = inst.dim) ∧
      inst.target.length = inst.dim ∧ LinearIndependent ℝ inst.basisVec ∧
      Submodule.span ℝ (Set.range inst.basisVec) = ⊤ ∧
      listToEuclidean inst.dim inst.target ≠ 0 ∧
      listToEuclidean inst.dim inst.target ∈ inst.uncertSubspace := Iff.rfl

/-- Prefix-free unary bit-string encoding of `BasisSpaceCoverageInstance`. -/
def encodeBasisSpaceCoverage (inst : BasisSpaceCoverageInstance) : List Bool :=
  Computability.encodeUnaryNat inst.dim ++ encodeIntMatrixUnary inst.basisCols ++
    encodeIntMatrixUnary inst.cCols ++ encodeIntListUnary inst.target ++
    Computability.encodeUnaryNat inst.budget

/-- Definitional unfolding of `encodeBasisSpaceCoverage`. -/
theorem encodeBasisSpaceCoverage_def (inst : BasisSpaceCoverageInstance) :
    encodeBasisSpaceCoverage inst =
      Computability.encodeUnaryNat inst.dim ++ encodeIntMatrixUnary inst.basisCols ++
        encodeIntMatrixUnary inst.cCols ++ encodeIntListUnary inst.target ++
        Computability.encodeUnaryNat inst.budget := rfl

private def decodeBasisSpaceCoverage (bs : List Bool) : Option BasisSpaceCoverageInstance :=
  (Computability.decodeUnaryNat bs).bind fun (d, r1) ↦
  (decodeSeqUnary (decodeSeqUnary decodeSignedUnary) r1).bind fun (bCols, r2) ↦
  (decodeSeqUnary (decodeSeqUnary decodeSignedUnary) r2).bind fun (cCols, r3) ↦
  (decodeSeqUnary decodeSignedUnary r3).bind fun (t, r4) ↦
  (Computability.decodeUnaryNat r4).bind fun (b, r5) ↦
  if r5 = [] then some ⟨d, bCols, cCols, t, b⟩ else none

/-- `encodeBasisSpaceCoverage` is injective. -/
theorem encodeBasisSpaceCoverage_injective : Function.Injective encodeBasisSpaceCoverage := by
  have hdec : ∀ inst, decodeBasisSpaceCoverage (encodeBasisSpaceCoverage inst) = some inst :=
    fun inst ↦ by
      simp only [encodeBasisSpaceCoverage_def, List.append_assoc, decodeBasisSpaceCoverage,
        Computability.decodeUnaryNat_encodeUnaryNat_append, Option.bind_some,
        decodeIntMatrixUnary_append, decodeIntListUnary_append]
      rw [← List.append_nil (Computability.encodeUnaryNat inst.budget),
        Computability.decodeUnaryNat_encodeUnaryNat_append]; rfl
  intro _ _ h; simpa [hdec] using congrArg decodeBasisSpaceCoverage h

/-- Decision language for the space coverage problem when `Q` is a basis of `ℝ^d` and `C` is
relatively open convex. -/
def basisSpaceCoverageLanguage : Set BasisSpaceCoverageInstance :=
  {inst | inst.IsWellFormed ∧
    ∃ D : Finset (EuclideanSpace ℝ (Fin inst.dim)), (D : Set _) ⊆ Set.range inst.basisVec ∧
      D.card ≤ inst.budget ∧
      IsSufficientDataset (convexHull ℝ {0, listToEuclidean inst.dim inst.target})
        (inst.uncertSubspace : Set _) (D : Set _)}

/-- Definitional unfolding of `basisSpaceCoverageLanguage`. -/
theorem basisSpaceCoverageLanguage_def :
    basisSpaceCoverageLanguage = {inst : BasisSpaceCoverageInstance | inst.IsWellFormed ∧
      ∃ D : Finset (EuclideanSpace ℝ (Fin inst.dim)), (D : Set _) ⊆ Set.range inst.basisVec ∧
        D.card ≤ inst.budget ∧
        IsSufficientDataset (convexHull ℝ {0, listToEuclidean inst.dim inst.target})
          (inst.uncertSubspace : Set _) (D : Set _)} := rfl

/-- Membership characterization for `basisSpaceCoverageLanguage`. -/
@[simp, grind =] theorem mem_basisSpaceCoverageLanguage_iff {inst : BasisSpaceCoverageInstance} :
    inst ∈ basisSpaceCoverageLanguage ↔ inst.IsWellFormed ∧
      ∃ D : Finset (EuclideanSpace ℝ (Fin inst.dim)), (D : Set _) ⊆ Set.range inst.basisVec ∧
        D.card ≤ inst.budget ∧
        IsSufficientDataset (convexHull ℝ {0, listToEuclidean inst.dim inst.target})
          (inst.uncertSubspace : Set _) (D : Set _) := Iff.rfl

/-- Concrete positive witness for `basisSpaceCoverageLanguage` (`C = span {[1, 0]} ⊊ ℝ²`). -/
def yesWitnessBasisSpaceCoverage : BasisSpaceCoverageInstance :=
  ⟨2, [[1, 0], [0, 1]], [[1, 0]], [1, 0], 1⟩

/-- Concrete negative witness for `basisSpaceCoverageLanguage` (well-formed,
`C = span {[1, 0]} ⊊ ℝ²`, budget `0` is insufficient for `[1, 0] ∈ C`). -/
def noWitnessBasisSpaceCoverage : BasisSpaceCoverageInstance :=
  ⟨2, [[1, 0], [0, 1]], [[1, 0]], [1, 0], 0⟩

private lemma stdBasis2_isWellFormed (b : ℕ) :
    (⟨2, [[1, 0], [0, 1]], [[1, 0]], [1, 0], b⟩ : BasisSpaceCoverageInstance).IsWellFormed := by
  let inst : BasisSpaceCoverageInstance := ⟨2, [[1, 0], [0, 1]], [[1, 0]], [1, 0], b⟩
  have hb_eq : inst.basisVec = colVec (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext j i; fin_cases j <;> fin_cases i <;> simp [inst, BasisSpaceCoverageInstance.basisVec]
  have ht_ne : listToEuclidean 2 inst.target ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [inst] at h0
  refine ⟨rfl, fun q hq ↦ ?_, fun c hc ↦ ?_, rfl,
    hb_eq ▸ linearIndependent_colVec_of_isUnit isUnit_one,
    hb_eq ▸ span_range_colVec_of_isUnit isUnit_one, ht_ne, Submodule.subset_span ⟨(0 : Fin 1), rfl⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl

/-- `yesWitnessBasisSpaceCoverage` belongs to `basisSpaceCoverageLanguage`. -/
theorem yesWitnessBasisSpaceCoverage_mem :
    yesWitnessBasisSpaceCoverage ∈ basisSpaceCoverageLanguage := by
  have hwf := stdBasis2_isWellFormed 1
  let v := listToEuclidean yesWitnessBasisSpaceCoverage.dim yesWitnessBasisSpaceCoverage.target
  have hv_mem : v ∈ yesWitnessBasisSpaceCoverage.uncertSubspace := hwf.2.2.2.2.2.2.2
  refine ⟨hwf, {v}, fun x hx ↦ ?_, by rw [Finset.card_singleton]; rfl, ?_⟩
  · rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hx) with rfl; exact ⟨(0 : Fin 2), rfl⟩
  · rw [isSufficientDataset_convexHull_zero_submodule_iff _ hv_mem]
    exact Submodule.mem_sup_right
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self v)))

/-- `noWitnessBasisSpaceCoverage` is well-formed (`IsWellFormed`). -/
theorem noWitnessBasisSpaceCoverage_isWellFormed : noWitnessBasisSpaceCoverage.IsWellFormed :=
  stdBasis2_isWellFormed 0

/-- `noWitnessBasisSpaceCoverage` does not belong to `basisSpaceCoverageLanguage`. -/
theorem noWitnessBasisSpaceCoverage_not_mem :
    noWitnessBasisSpaceCoverage ∉ basisSpaceCoverageLanguage := by
  rintro ⟨hwf, D, _, hDcard, hDsuff⟩
  rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hDcard)] at hDsuff
  rw [isSufficientDataset_convexHull_zero_submodule_iff _ hwf.2.2.2.2.2.2.2] at hDsuff
  simp only [Finset.coe_empty, Submodule.span_empty, sup_bot_eq, Submodule.mem_orthogonal] at hDsuff
  exact hwf.2.2.2.2.2.2.1 (inner_self_eq_zero.mp (hDsuff _ hwf.2.2.2.2.2.2.2))

/-- Non-vacuity: `basisSpaceCoverageLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_basisSpaceCoverageLanguage :
    ∃ x₁ x₂ : BasisSpaceCoverageInstance,
      x₁ ∈ basisSpaceCoverageLanguage ∧ x₂ ∉ basisSpaceCoverageLanguage :=
  ⟨yesWitnessBasisSpaceCoverage, noWitnessBasisSpaceCoverage, yesWitnessBasisSpaceCoverage_mem,
    noWitnessBasisSpaceCoverage_not_mem⟩

end EncodingsAndLanguages

/-! ### 4. X3C reductions and unconditional NP-hardness -/

section LocalCombinators
open Computability
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma pbools [Finite αΓ] (bs : List Bool) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun _ ↦ bs) := pconst bs
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma penc {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeUnaryNat (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryNat
private lemma pcell [Finite αΓ] {P : α → Bool} (hP : ComputableInPolyTime ea encodeBool P) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ if P x then [false, true, false] else [false, false]) :=
  ComputableInPolyTime.ite hP (pbools [false, true, false]) (pbools [false, false])
end LocalCombinators

section X3CHelpers
open Computability

private lemma list_map_range_getD {α : Type*} (k : ℕ) (f : ℕ → α) (d₀ : α)
    {i : ℕ} (hi : i < k) : ((List.range k).map f).getD i d₀ = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]; simp

private lemma decide_or3_eq (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    (decide a || decide b || decide c) = decide (a ∨ b ∨ c) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

private lemma encodeSignedUnary_ite (P : Prop) [Decidable P] :
    encodeSignedUnary (if P then 1 else 0) =
      if decide P then [false, true, false] else [false, false] := by
  by_cases h : P <;> simp only [h, ↓reduceIte, decide_true, decide_false] <;> rfl

private lemma list_flatMap_eq_range_flatMap {α β : Type*} (L : List α) (f : ℕ → List β)
    (g : α → List β) (h : ∀ j (hj : j < L.length), g (L[j]'hj) = f j) :
    L.flatMap g = (List.range L.length).flatMap f := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    simp only [List.length_cons, List.flatMap_cons, List.range_succ_eq_map, List.flatMap_map]
    exact congrArg₂ (· ++ ·) (h 0 (Nat.zero_lt_succ _))
      (ih (fun j ↦ f (j + 1)) fun j hj ↦ h (j + 1) (Nat.succ_lt_succ hj))

private lemma list_range_flatMap_congr {β : Type*} (k : ℕ) (f g : ℕ → List β)
    (h : ∀ i < k, f i = g i) : (List.range k).flatMap f = (List.range k).flatMap g :=
  List.flatMap_congr fun i hi ↦ h i (List.mem_range.mp hi)

private lemma encodeIntListUnary_range_ite (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    encodeIntListUnary ((List.range k).map fun i ↦ if P i then 1 else 0) =
      encodeUnaryNat k ++ (List.range k).flatMap fun i ↦
        if decide (P i) then [false, true, false] else [false, false] := by
  rw [encodeIntListUnary_def, List.length_map, List.length_range, List.flatMap_map]
  exact congrArg (_ ++ ·) (list_range_flatMap_congr k _ _ fun i _ ↦ encodeSignedUnary_ite (P i))

private lemma pairwiseDisjoint_of_card_biUnion_eq_sum {α : Type*} [DecidableEq α]
    (C : Finset (Finset α)) (heq : (C.biUnion id).card = ∑ S ∈ C, S.card) :
    (C : Set (Finset α)).PairwiseDisjoint id := by
  induction C using Finset.induction with
  | empty => simp
  | @insert S C' hSC' ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hSC'] at heq; dsimp only [id_eq] at heq
    have h2 : (C'.biUnion id).card ≤ ∑ T ∈ C', T.card := Finset.card_biUnion_le
    have hinter := Finset.card_union_add_card_inter S (C'.biUnion id)
    have hdisj : Disjoint S (C'.biUnion id) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨ih (by omega), fun T hTC' _ ↦ hdisj.mono_right (Finset.subset_biUnion_of_mem id hTC')⟩

private lemma exactCover_of_bounded_supp {I : ExactThreeCoverInstance} (hcan : I.IsCanonical)
    {d : ℕ} (D : Finset (EuclideanSpace ℝ (Fin d))) (hDcard : D.card ≤ I.numElts / 3)
    (supp : EuclideanSpace ℝ (Fin d) → Finset (Fin I.numElts))
    (hsupp_bound : ∀ q ∈ D, (supp q).card ≤ 3 ∧ ((supp q).card = 3 → supp q ∈ I.collection))
    (hcov : ∀ i : Fin I.numElts, ∃ q ∈ D, i ∈ supp q) : I.HasExactCover := by
  have hlen_le : I.numElts ≤ (D.biUnion supp).card := by
    simpa [Fintype.card_fin] using Finset.card_le_card (s := (Finset.univ : Finset (Fin I.numElts)))
      fun i _ ↦ let ⟨q, hqD, hiq⟩ := hcov i; Finset.mem_biUnion.mpr ⟨q, hqD, hiq⟩
  have hbi_le : (D.biUnion supp).card ≤ ∑ q ∈ D, (supp q).card := Finset.card_biUnion_le
  have hsum_le : ∑ q ∈ D, (supp q).card ≤ 3 * D.card :=
    (Finset.sum_le_sum fun q hq ↦ (hsupp_bound q hq).1).trans
      (by simp [Finset.sum_const, smul_eq_mul, mul_comm])
  have hdiv3 := Nat.mul_div_cancel' hcan.1.1
  have hbi_eq : (D.biUnion supp).card = ∑ q ∈ D, (supp q).card := by omega
  have huniv_eq := Finset.eq_univ_of_card (D.biUnion supp) (by rw [Fintype.card_fin]; omega)
  have hcard3 : ∀ q ∈ D, (supp q).card = 3 := fun q hq ↦ by
    by_contra hne
    have hlt := lt_of_le_of_ne (hsupp_bound q hq).1 hne
    have hsplit := Finset.add_sum_erase D (fun x ↦ (supp x).card) hq
    have hrest : ∑ x ∈ D.erase q, (supp x).card ≤ 3 * (D.card - 1) :=
      (Finset.sum_le_sum fun x hx ↦ (hsupp_bound x (Finset.erase_subset _ _ hx)).1).trans
        (by simp [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_erase_of_mem hq])
    have hposD := Finset.card_pos.mpr ⟨q, hq⟩; omega
  have hsupp_inj : Set.InjOn supp (D : Set _) := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    by_contra hne
    have hsub : D.biUnion supp ⊆ (D.erase q₁).biUnion supp :=
      Finset.biUnion_subset.mpr fun q hq ↦ by
        by_cases hqq₁ : q = q₁
        · subst hqq₁; exact heq ▸
            Finset.subset_biUnion_of_mem supp (Finset.mem_erase.mpr ⟨Ne.symm hne, hq₂⟩)
        · exact Finset.subset_biUnion_of_mem supp (Finset.mem_erase.mpr ⟨hqq₁, hq⟩)
    have hcard_lt := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum_split := (Finset.add_sum_erase D (fun q ↦ (supp q).card) hq₁).symm
    have h3 := hcard3 q₁ hq₁; omega
  let C := D.image supp; have hbi_c : C.biUnion id = D.biUnion supp := by ext x; simp [C]
  refine ⟨C, (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion I C).mpr
    ⟨fun S hS ↦ ?_, pairwiseDisjoint_of_card_biUnion_eq_sum C ?_, hbi_c.trans huniv_eq⟩⟩
  · obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.mp hS; exact (hsupp_bound q hqD).2 (hcard3 q hqD)
  · rw [hbi_c, Finset.sum_image (fun x hx y hy heq ↦ hsupp_inj hx hy heq), hbi_eq]

/-- Indicator vector of triple `t` over `Fin n` as a `List ℤ` of length `n`. -/
def x3cTripleIndicator (n : ℕ) (t : ExactThreeCoverTriple) : List ℤ :=
  (List.range n).map fun i ↦ if i = t.a₁ ∨ i = t.a₂ ∨ i = t.a₃ then 1 else 0

private lemma x3cTripleIndicator_length (n : ℕ) (t : ExactThreeCoverTriple) :
    (x3cTripleIndicator n t).length = n := by simp [x3cTripleIndicator]

private lemma x3cTripleIndicator_getD (n : ℕ) (t : ExactThreeCoverTriple) (i : Fin n) :
    ((x3cTripleIndicator n t).getD i.1 0 : ℝ) = if i ∈ t.toFinset n then 1 else 0 := by
  rw [x3cTripleIndicator, list_map_range_getD n _ 0 i.2]
  simp only [ExactThreeCoverTriple.mem_toFinset_iff]
  by_cases h : i.1 = t.a₁ ∨ i.1 = t.a₂ ∨ i.1 = t.a₃ <;> simp [h]

private lemma x3c_exactCover_to_sum {I : ExactThreeCoverInstance}
    {C : Finset (Finset (Fin I.numElts))} (hC : I.IsExactCover C) {n' : ℕ}
    (f : Finset (Fin I.numElts) → EuclideanSpace ℝ (Fin n'))
    (hf : ∀ S ∈ C, ∀ (i : Fin I.numElts) (h : i.1 < n'),
      f S ⟨i.1, h⟩ = if i ∈ S then 1 else 0) (i : Fin I.numElts) (hi : i.1 < n') :
    (∑ S ∈ C, f S) ⟨i.1, hi⟩ = 1 := by
  obtain ⟨S₀, ⟨hS₀C, hiS₀⟩, huniq⟩ := hC.2 i
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single S₀]
  · rw [hf S₀ hS₀C i hi]; simp [hiS₀]
  · intro S hSC hne; exact (hf S hSC i hi).trans (ite_eq_right fun hiS ↦ hne (huniq S ⟨hSC, hiS⟩))
  · intro hnot; exact False.elim (hnot hS₀C)

private lemma coord_eq_zero_of_span_zero {n n' : ℕ} (h : n ≤ n')
    (D : Finset (EuclideanSpace ℝ (Fin n'))) (c : D → ℝ) {w : EuclideanSpace ℝ (Fin n')}
    (hw : ∑ a : D, c a • a.1 = w) (i : Fin n) (hwi : w ⟨i.1, by omega⟩ = 1) :
    ∃ q ∈ D, q ⟨i.1, by omega⟩ ≠ 0 := by
  by_contra hnone; push Not at hnone
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n') ↦ x ⟨i.1, by omega⟩) hw
  change (∑ a : D, c a • a.1).ofLp ⟨i.1, by omega⟩ = w ⟨i.1, by omega⟩ at hi
  rw [WithLp.ofLp_sum, Finset.sum_apply, hwi,
    Finset.sum_eq_zero fun a _ ↦ by simp [hnone a.1 a.2]] at hi
  exact zero_ne_one hi

/-- Generating columns `{e_0, ..., e_{n-1}}` of `C = {c | ∀ i ≥ n, c i = 0}` in `ℝ^{n + m}`. -/
def x3cBasisUncertCols (n m : ℕ) : List (List ℤ) :=
  (List.range n).map fun k ↦ (List.range (n + m)).map fun i ↦ if i = k then 1 else 0

private lemma x3cBasisUncertCols_length (n m : ℕ) :
    (x3cBasisUncertCols n m).length = n := by simp [x3cBasisUncertCols]

private lemma x3cBasisUncertCols_apply (n m : ℕ) {k : ℕ} (hk : k < n) (i : Fin (n + m)) :
    listToEuclidean (n + m)
      ((x3cBasisUncertCols n m)[k]'(by simp [x3cBasisUncertCols, hk])) i =
        if i.1 = k then 1 else 0 := by
  simp only [x3cBasisUncertCols, List.getElem_map, List.getElem_range, listToEuclidean_apply]
  rw [list_map_range_getD (n + m) _ 0 i.2]; split_ifs <;> simp

private lemma eq_sum_basisCols {n m : ℕ} (col : Fin n → EuclideanSpace ℝ (Fin (n + m)))
    (hcol : ∀ (k : Fin n) (i : Fin (n + m)), col k i = if i.1 = k.1 then 1 else 0)
    (x : EuclideanSpace ℝ (Fin (n + m))) (hx : ∀ i : Fin (n + m), n ≤ i.1 → x i = 0) :
    x = ∑ k : Fin n, x ⟨k.1, by omega⟩ • col k := by
  ext i; change x.ofLp i = _; rw [WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hin : i.1 < n
  · rw [Finset.sum_eq_single ⟨i.1, hin⟩]
    · simp [hcol ⟨i.1, hin⟩ i]
    · intro k _ hne; simp [hcol k i, show i.1 ≠ k.1 from fun h ↦ hne (Fin.ext h.symm)]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  · rw [show x.ofLp i = 0 from hx i (Nat.le_of_not_lt hin)]
    exact (Finset.sum_eq_zero fun k _ ↦ by simp [hcol k i, show i.1 ≠ k.1 by omega]).symm

private lemma supp_triple_bound {I : ExactThreeCoverInstance} (hcan : I.IsCanonical)
    {d : ℕ} {q : EuclideanSpace ℝ (Fin d)} (hn : I.numElts ≤ d)
    (supp : EuclideanSpace ℝ (Fin d) → Finset (Fin I.numElts))
    {tIdx : ℕ} (htIdx : tIdx < I.triples.length)
    (hq : ∀ i : Fin I.numElts, q ⟨i.1, by omega⟩ =
      if i ∈ (I.triples[tIdx]'htIdx).toFinset I.numElts then 1 else 0)
    (hsupp : supp q = Finset.univ.filter fun i : Fin I.numElts ↦ q ⟨i.1, by omega⟩ ≠ 0) :
    (supp q).card ≤ 3 ∧ ((supp q).card = 3 → supp q ∈ I.collection) := by
  have heq : supp q = (I.triples[tIdx]'htIdx).toFinset I.numElts := by
    ext i; rw [hsupp, Finset.mem_filter, hq i]; simp only [Finset.mem_univ, true_and, ne_eq]
    split_ifs with hi <;> simp [hi]
  have ht := List.getElem_mem htIdx
  exact heq ▸ ⟨(ExactThreeCoverTriple.card_toFinset_of_wellFormed (hcan.1.2 _ ht)).le,
    fun _ ↦ ExactThreeCoverInstance.mem_collection_iff.mpr ⟨_, ht, rfl⟩⟩

private lemma supp_singleton_bound {I : ExactThreeCoverInstance} {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d)} (hn : I.numElts ≤ d)
    (supp : EuclideanSpace ℝ (Fin d) → Finset (Fin I.numElts)) {k : ℕ} (hk : k < I.numElts)
    (hq : ∀ i : Fin I.numElts, q ⟨i.1, by omega⟩ = if i.1 = k then 1 else 0)
    (hsupp : supp q = Finset.univ.filter fun i : Fin I.numElts ↦ q ⟨i.1, by omega⟩ ≠ 0) :
    (supp q).card ≤ 3 ∧ ((supp q).card = 3 → supp q ∈ I.collection) := by
  have heq : supp q = {⟨k, hk⟩} := by
    ext i; rw [hsupp, Finset.mem_filter, hq i]
    simp only [Finset.mem_univ, true_and, ne_eq, Finset.mem_singleton, Fin.ext_iff]
    split_ifs with heq <;> simp [heq]
  rw [heq, Finset.card_singleton]; exact ⟨by omega, fun h ↦ absurd h (by omega)⟩

end X3CHelpers

section SpaceCoverageReduction
open Computability

/-- Canonical polynomial-time reduction from `canonicalExactThreeCoverLanguage` to
`spaceCoverageLanguage`, appending `{e_0, ..., e_{n-1}}` so the
space-coverage precondition `target ∈ span Q` always holds. -/
def reduceX3CToSpaceCoverage (I : ExactThreeCoverInstance) : SpaceCoverageInstance :=
  if ¬ I.IsCanonical then noWitnessSpaceCoverage
  else if I.numElts = 0 then yesWitnessSpaceCoverage
  else ⟨I.numElts, I.triples.map (x3cTripleIndicator I.numElts) ++
      x3cBasisUncertCols I.numElts 0,
    List.replicate I.numElts 1, I.numElts / 3⟩

private lemma reduceX3C_nontrivial_span_eq_top (I : ExactThreeCoverInstance) :
    let inst : SpaceCoverageInstance := ⟨I.numElts,
      I.triples.map (x3cTripleIndicator I.numElts) ++ x3cBasisUncertCols I.numElts 0,
      List.replicate I.numElts 1, I.numElts / 3⟩
    Submodule.span ℝ inst.querySet = ⊤ := by
  intro inst; rw [eq_top_iff]; intro x _; let m := I.triples.length
  let col : Fin I.numElts → EuclideanSpace ℝ (Fin I.numElts) := fun k ↦ listToEuclidean I.numElts
    ((x3cBasisUncertCols I.numElts 0)[k.1]'(by simp [x3cBasisUncertCols_length, k.2]))
  rw [eq_sum_basisCols (m := 0) col (fun k i ↦ x3cBasisUncertCols_apply I.numElts 0 k.2 i) x
    fun i _ ↦ absurd i.2 (by omega)]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hm_le : (I.triples.map (x3cTripleIndicator I.numElts)).length ≤ m + k.1 := by simp [m]
  have hget : inst.queries[m + k.1]'(by simp [inst, m, x3cBasisUncertCols_length, k.2]) =
      (x3cBasisUncertCols I.numElts 0)[k.1]'(by simp [x3cBasisUncertCols_length, k.2]) := by
    simp only [inst, List.getElem_append_right hm_le, List.length_map]; congr 1; omega
  refine ⟨⟨m + k.1, by simp [inst, m, x3cBasisUncertCols_length, k.2]⟩, ?_⟩
  dsimp only [col]; rw [hget]

/-- Every reduced instance `reduceX3CToSpaceCoverage I` is well-formed (including the
space-coverage precondition `target ∈ Submodule.span ℝ inst.querySet`). -/
theorem reduceX3CToSpaceCoverage_isWellFormed (I : ExactThreeCoverInstance) :
    (reduceX3CToSpaceCoverage I).IsWellFormed := by
  by_cases hcan : I.IsCanonical
  · by_cases hn0 : I.numElts = 0
    · simp only [reduceX3CToSpaceCoverage, hcan, not_true_eq_false, ↓reduceIte, hn0]
      exact yesWitnessSpaceCoverage_mem.1
    · have hpos : 0 < I.numElts := Nat.pos_of_ne_zero hn0
      simp only [reduceX3CToSpaceCoverage, hcan, not_true_eq_false, ↓reduceIte, hn0]
      refine ⟨by simp, fun q hq ↦ ?_, fun h ↦ ?_,
        by rw [reduceX3C_nontrivial_span_eq_top I]; exact Submodule.mem_top⟩
      · rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq; exact x3cTripleIndicator_length I.numElts t
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; simp
      · have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, hpos⟩
        simp [List.getD_eq_getElem?_getD, hpos] at h0
  · simp only [reduceX3CToSpaceCoverage, hcan, not_false_eq_true, ↓reduceIte]
    exact noWitnessSpaceCoverage_isWellFormed

/-- Exact soundness and completeness of `reduceX3CToSpaceCoverage`. -/
theorem reduceX3CToSpaceCoverage_mem_iff (I : ExactThreeCoverInstance) :
    I ∈ canonicalExactThreeCoverLanguage ↔
      reduceX3CToSpaceCoverage I ∈ spaceCoverageLanguage := by
  by_cases hcan : I.IsCanonical
  · by_cases hn0 : I.numElts = 0
    · simp only [reduceX3CToSpaceCoverage, hcan, not_true_eq_false, ↓reduceIte, hn0]
      exact iff_of_true ⟨hcan, ⟨∅, Finset.empty_subset _, fun x ↦ Fin.elim0 (hn0 ▸ x)⟩⟩
        yesWitnessSpaceCoverage_mem
    · simp only [reduceX3CToSpaceCoverage, hcan, not_true_eq_false, ↓reduceIte, hn0]
      let inst : SpaceCoverageInstance := ⟨I.numElts,
        I.triples.map (x3cTripleIndicator I.numElts) ++ x3cBasisUncertCols I.numElts 0,
        List.replicate I.numElts 1, I.numElts / 3⟩
      let targetV := listToEuclidean I.numElts inst.target
      have htarget_apply : ∀ i : Fin I.numElts, targetV i = 1 :=
        fun i ↦ by simp [targetV, inst, List.getD_eq_getElem?_getD, i.2]
      have hwf_inst : inst.IsWellFormed := by
        have h := reduceX3CToSpaceCoverage_isWellFormed I
        simp only [reduceX3CToSpaceCoverage, hcan, not_true_eq_false, ↓reduceIte, hn0] at h
        exact h
      change I ∈ canonicalExactThreeCoverLanguage ↔ inst ∈ spaceCoverageLanguage
      rw [mem_canonicalExactThreeCoverLanguage_iff, mem_spaceCoverageLanguage_iff]
      constructor
      · rintro ⟨_, C, hC⟩
        let vecOf : Finset (Fin I.numElts) → EuclideanSpace ℝ (Fin I.numElts) :=
          fun S ↦ WithLp.toLp 2 (fun i ↦ if i ∈ S then 1 else 0)
        refine ⟨hwf_inst, C.image vecOf, fun x hx ↦ ?_, Finset.card_image_le.trans
          (by have := hcan.1.card_cover_mul_three hC; dsimp only [inst]; omega), ?_⟩
        · obtain ⟨S, hSC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          obtain ⟨t, ht, rfl⟩ := ExactThreeCoverInstance.mem_collection_iff.mp (hC.1 hSC)
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
          have hlt : j < (I.triples.map (x3cTripleIndicator I.numElts)).length := by simp [hj]
          refine ⟨⟨j, by simp only [inst, List.length_append, List.length_map]; omega⟩, ?_⟩
          ext i; simp only [inst, List.getElem_append_left hlt, List.getElem_map,
            listToEuclidean_apply, vecOf]
          exact x3cTripleIndicator_getD I.numElts (I.triples[j]'hj) i
        · rw [isSufficientDataset_convexHull_zero_univ_iff]
          have hsum_eq : targetV = ∑ S ∈ C, vecOf S := by
            ext i; rw [htarget_apply i]
            exact (x3c_exactCover_to_sum hC vecOf (fun S _ i _ ↦ rfl) i i.2).symm
          change targetV ∈ _; rw [hsum_eq]; exact Submodule.sum_mem _ fun S hS ↦
            Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hS))
      · rintro ⟨_, D, hDQ, hDcard, hDsuff⟩; refine ⟨hcan, ?_⟩
        rw [isSufficientDataset_convexHull_zero_univ_iff] at hDsuff
        obtain ⟨c, hcsum⟩ := Submodule.mem_span_finset'.mp hDsuff
        let supp : EuclideanSpace ℝ (Fin I.numElts) → Finset (Fin I.numElts) :=
          fun q ↦ Finset.univ.filter fun i ↦ q i ≠ 0
        refine exactCover_of_bounded_supp hcan D hDcard supp (fun q hq ↦ ?_) fun i ↦ ?_
        · obtain ⟨j, hj⟩ := hDQ hq
          by_cases hjm : j.1 < I.triples.length
          · refine supp_triple_bound hcan le_rfl supp hjm (fun i ↦ ?_) rfl
            have hlt : j.1 < (I.triples.map (x3cTripleIndicator I.numElts)).length := by simp [hjm]
            rw [← hj]; simp only [inst, listToEuclidean_apply, List.getElem_append_left hlt,
              List.getElem_map, x3cTripleIndicator_getD]
          · have hk : j.1 - I.triples.length < I.numElts := by
              have := j.2; simp only [inst, List.length_append, List.length_map,
                x3cBasisUncertCols_length] at this; omega
            have hle : (I.triples.map (x3cTripleIndicator I.numElts)).length ≤ j.1 := by simp; omega
            refine supp_singleton_bound le_rfl supp hk (fun i ↦ ?_) rfl
            rw [← hj]; simp only [inst, List.getElem_append_right hle, List.length_map]
            exact x3cBasisUncertCols_apply I.numElts 0 hk i
        · obtain ⟨q, hqD, hqi⟩ := coord_eq_zero_of_span_zero le_rfl D c hcsum i (htarget_apply i)
          exact ⟨q, hqD, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hqi⟩⟩
  · simp only [reduceX3CToSpaceCoverage, hcan, not_false_eq_true, ↓reduceIte]
    exact iff_of_false (fun h ↦ hcan h.1) noWitnessSpaceCoverage_not_mem

/-- `reduceX3CToSpaceCoverage` is computable in polynomial time under
`(encodeExactThreeCover, encodeSpaceCoverage)`. -/
theorem computableInPolyTime_reduceX3CToSpaceCoverage :
    ComputableInPolyTime encodeExactThreeCover encodeSpaceCoverage reduceX3CToSpaceCoverage := by
  let encP := encodeProdList encodeExactThreeCover unaryUnit
  let encQ := encodeProdList encP unaryUnit
  have hn := computableInPolyTime_numElts_exactThreeCover
  have hm := computableInPolyTime_numTriples_exactThreeCover
  have hnP : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.numElts) := pfst.comp hn
  have hIJ : ComputableInPolyTime encQ encP (fun q ↦ (q.1.1, q.1.2)) :=
    (pfst.comp pfst).prodMk (pfst.comp psnd)
  have hhit := ((peq psnd (hIJ.comp computableInPolyTime_tripleA1)).or
    (peq psnd (hIJ.comp computableInPolyTime_tripleA2))).or
    (peq psnd (hIJ.comp computableInPolyTime_tripleA3))
  have hcol := papp (penc hnP) (hnP.build_flatMap_bool (pcell hhit))
  have hbcol := papp (penc hnP) (hnP.build_flatMap_bool (pcell (peq psnd (pfst.comp psnd))))
  have hqs := papp (penc ((hm.prodMk hn).comp computableInPolyTime_add_unary))
    (papp (hm.build_flatMap_bool hcol) (hn.build_flatMap_bool hbcol))
  have htarg := papp (penc hn) (hn.build_flatMap_bool (pbools [false, true, false]))
  have hbud := penc ((hn.prodMk (pconst 3)).comp computableInPolyTime_div_unary)
  have hmain := papp (papp (papp (penc hn) hqs) htarg) hbud
  have hcomb := ComputableInPolyTime.ite computableInPolyTime_isCanonical_exactThreeCover.not
    (pbools (encodeSpaceCoverage noWitnessSpaceCoverage))
    (ComputableInPolyTime.ite (peq hn (pconst 0))
      (pbools (encodeSpaceCoverage yesWitnessSpaceCoverage)) hmain)
  refine hcomb.of_encode_eq fun I ↦ ?_
  by_cases hcanI : I.IsCanonical
  · by_cases hn0 : I.numElts = 0
    · simp only [reduceX3CToSpaceCoverage, hcanI, not_true_eq_false, ↓reduceIte, hn0,
        decide_true, Bool.not_true, Bool.false_eq_true]
    · simp only [reduceX3CToSpaceCoverage, hcanI, not_true_eq_false, ↓reduceIte, hn0,
        encodeSpaceCoverage_def, encodeIntMatrixUnary_def, decide_true, Bool.not_true,
        Bool.false_eq_true, List.length_append, List.length_map, x3cBasisUncertCols_length,
        List.flatMap_append, Function.comp_apply]
      congr 1; congr 1
      · congr 1; congr 1; congr 1
        · rw [List.flatMap_map]; refine list_flatMap_eq_range_flatMap I.triples _ _ fun j hj ↦ ?_
          rw [x3cTripleIndicator, encodeIntListUnary_range_ite]; congr 1
          refine list_range_flatMap_congr I.numElts _ _ fun i _ ↦ ?_
          simp only [tripleA1_of_lt hj, tripleA2_of_lt hj, tripleA3_of_lt hj, decide_or3_eq]
        · rw [x3cBasisUncertCols, List.flatMap_map]
          exact list_range_flatMap_congr _ _ _ fun _ _ ↦ encodeIntListUnary_range_ite _ _
      · rw [show List.replicate I.numElts (1 : ℤ) = (List.range I.numElts).map
          (fun _ ↦ if True then (1 : ℤ) else 0) from List.ext_getElem (by simp) fun _ _ _ ↦ by simp,
          encodeIntListUnary_range_ite]; simp
  · simp only [reduceX3CToSpaceCoverage, hcanI, not_false_eq_true, ↓reduceIte, decide_false,
      Bool.not_false]

/-- Poly-time many-one reduction from X3C to `spaceCoverageLanguage`. -/
theorem polyTimeManyOneReducible_exactThreeCover_spaceCoverage :
    Computability.PolyTimeManyOneReducible encodeExactThreeCover encodeSpaceCoverage
      Computability.canonicalExactThreeCoverLanguage spaceCoverageLanguage :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨reduceX3CToSpaceCoverage, computableInPolyTime_reduceX3CToSpaceCoverage,
      reduceX3CToSpaceCoverage_mem_iff⟩

/-- **Unconditional $\mathrm{NP}$-hardness of `spaceCoverageLanguage`**
under `encodeSpaceCoverage` (under standard Lean axioms). -/
theorem spaceCoverageLanguage_isNPHard :
    Computability.IsNPHard encodeSpaceCoverage spaceCoverageLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible
    (Computability.polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_exactThreeCover_spaceCoverage)

end SpaceCoverageReduction

section BasisSpaceCoverageReduction
open Computability

/-- Columns of the `(n + m) × (n + m)` upper-unitriangular basis matrix `[[I_n, A], [0, I_m]]`
for an X3C instance `I` with `n = I.numElts` and `m = I.triples.length`. -/
def x3cBasisMatrixCols (I : ExactThreeCoverInstance) : List (List ℤ) :=
  let n := I.numElts; let m := I.triples.length
  (List.range (n + m)).map fun j ↦ (List.range (n + m)).map fun i ↦
    if j < n then (if i = j then 1 else 0)
    else if i < n then
      let t := I.triples.getD (j - n) ⟨0, 0, 0⟩
      (if i = t.a₁ ∨ i = t.a₂ ∨ i = t.a₃ then 1 else 0)
    else (if i = j then 1 else 0)

/-- Canonical polynomial-time reduction from `canonicalExactThreeCoverLanguage` to
`basisSpaceCoverageLanguage`. -/
def reduceX3CToBasisSpaceCoverage (I : ExactThreeCoverInstance) : BasisSpaceCoverageInstance :=
  if ¬ I.IsCanonical then noWitnessBasisSpaceCoverage
  else if I.numElts = 0 then yesWitnessBasisSpaceCoverage
  else if I.triples.length = 0 then noWitnessBasisSpaceCoverage
  else let n := I.numElts; let m := I.triples.length
    ⟨n + m, x3cBasisMatrixCols I, x3cBasisUncertCols n m,
      (List.range (n + m)).map fun i ↦ if i < n then 1 else 0, n / 3⟩

private lemma x3cBasisMatrixCols_length (I : ExactThreeCoverInstance) :
    (x3cBasisMatrixCols I).length = I.numElts + I.triples.length := by simp [x3cBasisMatrixCols]

private lemma x3cBasisMatrix_getD (I : ExactThreeCoverInstance)
    {i j : ℕ} (hi : i < I.numElts + I.triples.length)
    (hj : j < I.numElts + I.triples.length) :
    ((x3cBasisMatrixCols I)[j]'(by simp [x3cBasisMatrixCols, hj])).getD i 0 =
      if j < I.numElts then (if i = j then 1 else 0)
      else if i < I.numElts then
        let t := I.triples.getD (j - I.numElts) ⟨0, 0, 0⟩
        (if i = t.a₁ ∨ i = t.a₂ ∨ i = t.a₃ then 1 else 0)
      else (if i = j then 1 else 0) := by
  simp only [x3cBasisMatrixCols, List.getElem_map, List.getElem_range]
  exact list_map_range_getD (I.numElts + I.triples.length) _ 0 hi

private lemma x3cBasisMatrix_isUnit (I : ExactThreeCoverInstance) :
    let d := I.numElts + I.triples.length
    let B : Matrix (Fin d) (Fin d) ℝ := fun i j ↦
      listToEuclidean d ((x3cBasisMatrixCols I)[j.1]'(x3cBasisMatrixCols_length I ▸ j.2)) i
    IsUnit B := by
  intro d B
  have hdiag : ∀ i : Fin d, B i i = 1 := fun i ↦ by
    dsimp only [B]; rw [listToEuclidean_apply, x3cBasisMatrix_getD I i.2 i.2]
    by_cases hin : i.1 < I.numElts <;> simp [hin]
  have hut : B.IsUpperTriangular := fun i j hij ↦ by
    have hlt : j.1 < i.1 := hij
    dsimp only [B]; rw [listToEuclidean_apply, x3cBasisMatrix_getD I i.2 j.2]
    by_cases hjn : j.1 < I.numElts
    · simp [hjn, show i.1 ≠ j.1 by omega]
    · have hin : ¬ i.1 < I.numElts := by omega
      simp [hjn, hin, show i.1 ≠ j.1 by omega]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hut]; simp [hdiag]

private lemma x3cBasisUncertSubspace_mem_iff (n m : ℕ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    x ∈ (⟨n + m, [], x3cBasisUncertCols n m, [], 0⟩ : BasisSpaceCoverageInstance).uncertSubspace ↔
      ∀ i : Fin (n + m), n ≤ i.1 → x i = 0 := by
  rw [BasisSpaceCoverageInstance.uncertSubspace_def]
  constructor
  · intro hx i hi; induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; have hj : j.1 < n := by simpa [x3cBasisUncertCols] using j.2
                 rw [x3cBasisUncertCols_apply n m hj i]; simp [show i.1 ≠ j.1 by omega]
    | zero => simp | add _ _ _ _ ha hb => simp [ha, hb] | smul _ _ _ ha => simp [ha]
  · intro hx
    let col : Fin n → EuclideanSpace ℝ (Fin (n + m)) := fun k ↦ listToEuclidean (n + m)
      ((x3cBasisUncertCols n m)[k.1]'(by simp [x3cBasisUncertCols, k.2]))
    rw [eq_sum_basisCols col (fun k i ↦ x3cBasisUncertCols_apply n m k.2 i) x hx]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨k.1, by simp [x3cBasisUncertCols, k.2]⟩, rfl⟩)

private lemma x3cBasisUncertSubspace_orthogonal_mem_iff (n m : ℕ)
    (u : EuclideanSpace ℝ (Fin (n + m))) :
    u ∈ ((⟨n + m, [], x3cBasisUncertCols n m, [], 0⟩ :
        BasisSpaceCoverageInstance).uncertSubspace)ᗮ ↔ ∀ i : Fin (n + m), i.1 < n → u i = 0 := by
  rw [Submodule.mem_orthogonal']
  refine ⟨fun hu i hi ↦ ?_, fun hu z hz ↦ ?_⟩
  · let e : EuclideanSpace ℝ (Fin (n + m)) := EuclideanSpace.single i (1 : ℝ)
    simpa [e, PiLp.inner_apply, PiLp.single_apply] using hu e
      ((x3cBasisUncertSubspace_mem_iff n m e).mpr fun j _ ↦
        by simp [e, Fin.ne_of_val_ne (by omega : j.1 ≠ i.1)])
  · rw [x3cBasisUncertSubspace_mem_iff] at hz; rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases hin : i.1 < n <;>
      simp [hin, hu, hz, Nat.le_of_not_lt]

/-- Exact soundness and completeness of `reduceX3CToBasisSpaceCoverage`. -/
theorem reduceX3CToBasisSpaceCoverage_mem_iff (I : ExactThreeCoverInstance) :
    I ∈ canonicalExactThreeCoverLanguage ↔
      reduceX3CToBasisSpaceCoverage I ∈ basisSpaceCoverageLanguage := by
  by_cases hcan : I.IsCanonical
  · by_cases hn0 : I.numElts = 0
    · simp only [reduceX3CToBasisSpaceCoverage, hcan, not_true_eq_false, ↓reduceIte, hn0]
      exact iff_of_true ⟨hcan, ⟨∅, Finset.empty_subset _, fun x ↦ Fin.elim0 (hn0 ▸ x)⟩⟩
        yesWitnessBasisSpaceCoverage_mem
    · have hpos : 0 < I.numElts := Nat.pos_of_ne_zero hn0
      by_cases hm0 : I.triples.length = 0
      · simp only [reduceX3CToBasisSpaceCoverage, hcan, not_true_eq_false, ↓reduceIte, hn0, hm0]
        refine iff_of_false ?_ noWitnessBasisSpaceCoverage_not_mem
        rintro ⟨_, C, hC⟩; obtain ⟨S, ⟨hSC, _⟩, _⟩ := hC.2 ⟨0, hpos⟩
        obtain ⟨t, ht, _⟩ := ExactThreeCoverInstance.mem_collection_iff.mp (hC.1 hSC)
        rw [List.eq_nil_of_length_eq_zero hm0] at ht; simp at ht
      · simp only [reduceX3CToBasisSpaceCoverage, hcan, not_true_eq_false, ↓reduceIte, hn0, hm0]
        let n := I.numElts; let m := I.triples.length; let d := n + m
        let inst : BasisSpaceCoverageInstance := ⟨d, x3cBasisMatrixCols I, x3cBasisUncertCols n m,
          (List.range d).map fun i ↦ if i < n then 1 else 0, n / 3⟩
        let B : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ listToEuclidean d
          ((x3cBasisMatrixCols I)[j.1]'(x3cBasisMatrixCols_length I ▸ j.2)) i
        have hlen_cols : inst.basisCols.length = d := x3cBasisMatrixCols_length I
        have hbv : inst.basisVec = colVec B ∘ Fin.cast hlen_cols := by ext j i; rfl
        have hli : LinearIndependent ℝ inst.basisVec := hbv ▸
          (linearIndependent_colVec_of_isUnit (x3cBasisMatrix_isUnit I)).comp _
            fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
        have hspan : Submodule.span ℝ (Set.range inst.basisVec) = ⊤ := by
          have hsr : Function.Surjective (Fin.cast hlen_cols) :=
            fun j ↦ ⟨Fin.cast hlen_cols.symm j, rfl⟩
          rw [hbv, hsr.range_comp]; exact span_range_colVec_of_isUnit (x3cBasisMatrix_isUnit I)
        let targetV := listToEuclidean d inst.target
        have htarget_lt : ∀ i : Fin d, i.1 < n → targetV i = 1 :=
          fun i hi ↦ by simp [targetV, inst, hi]
        have huncert_eq : inst.uncertSubspace = (⟨d, [], x3cBasisUncertCols n m, [], 0⟩ :
            BasisSpaceCoverageInstance).uncertSubspace := rfl
        have htarget_in : targetV ∈ inst.uncertSubspace :=
          (huncert_eq ▸ x3cBasisUncertSubspace_mem_iff n m targetV).mpr fun i hi ↦ by
            simp [targetV, inst, show ¬ i.1 < n by omega]
        have htarget_ne : targetV ≠ 0 := fun h ↦ by
          have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, by omega⟩
          simp [show targetV ⟨0, by omega⟩ = 1 from htarget_lt ⟨0, by omega⟩ hpos] at h0
        have hwf_inst : inst.IsWellFormed := ⟨hlen_cols, fun q hq ↦
          let ⟨_, _, hj⟩ := List.mem_map.mp hq; hj ▸ by simp [inst, d, n, m],
          fun c hc ↦ let ⟨_, _, hk⟩ := List.mem_map.mp hc; hk ▸ by simp [inst, d, n, m],
          by simp [inst], hli, hspan, htarget_ne, htarget_in⟩
        have hcol_unit : ∀ (j : Fin d), j.1 < n → ∀ (i : Fin n),
            colVec B j ⟨i.1, by omega⟩ = if i.1 = j.1 then 1 else 0 := fun j hj i ↦ by
          rw [colVec_apply]; dsimp only [B]
          rw [listToEuclidean_apply, x3cBasisMatrix_getD I (by omega) j.2]
          simp only [show j.1 < I.numElts from hj, ↓reduceIte]; split_ifs <;> simp
        have hcol_triple : ∀ (tIdx : ℕ) (htIdx : tIdx < m) (i : Fin n),
            colVec B ⟨n + tIdx, by omega⟩ ⟨i.1, by omega⟩ =
              if i ∈ (I.triples[tIdx]'htIdx).toFinset n then 1 else 0 := fun tIdx htIdx i ↦ by
          rw [colVec_apply]; dsimp only [B]; rw [listToEuclidean_apply,
            x3cBasisMatrix_getD I (by omega) (by omega)]
          simp only [show ¬ n + tIdx < I.numElts by omega, ↓reduceIte,
            show i.1 < I.numElts from i.2, show n + tIdx - I.numElts = tIdx by omega,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htIdx, Option.getD_some,
            ExactThreeCoverTriple.mem_toFinset_iff]
          by_cases h : i.1 = (I.triples[tIdx]'htIdx).a₁ ∨
              i.1 = (I.triples[tIdx]'htIdx).a₂ ∨ i.1 = (I.triples[tIdx]'htIdx).a₃ <;> simp [h]
        change I ∈ canonicalExactThreeCoverLanguage ↔ inst ∈ basisSpaceCoverageLanguage
        rw [mem_canonicalExactThreeCoverLanguage_iff, mem_basisSpaceCoverageLanguage_iff]
        constructor
        · rintro ⟨_, C, hC⟩
          have hex : ∀ S : C, ∃ tIdx : Fin m, (I.triples[tIdx.1]'tIdx.2).toFinset n = S.1 := by
            rintro ⟨S, hSC⟩
            obtain ⟨t, ht, hSt⟩ := ExactThreeCoverInstance.mem_collection_iff.mp (hC.1 hSC)
            obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem ht; exact ⟨⟨j, hj⟩, hjt ▸ hSt⟩
          classical
          choose idx hidx using hex
          let chooseCol : Finset (Fin n) → EuclideanSpace ℝ (Fin d) := fun S ↦
            if hS : S ∈ C then colVec B ⟨n + (idx ⟨S, hS⟩).1, by omega⟩ else 0
          refine ⟨hwf_inst, C.image chooseCol, fun x hx ↦ ?_, Finset.card_image_le.trans
            (by have := hcan.1.card_cover_mul_three hC; dsimp only [inst, n]; omega), ?_⟩
          · obtain ⟨S, hSC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
            simp only [chooseCol, hSC, ↓reduceDIte]
            exact ⟨Fin.cast hlen_cols.symm ⟨n + (idx ⟨S, hSC⟩).1, by omega⟩, by simp [hbv]⟩
          · rw [isSufficientDataset_convexHull_zero_submodule_iff _ htarget_in]
            let w := ∑ S ∈ C, chooseCol S
            have hu_mem : targetV - w ∈ inst.uncertSubspaceᗮ := by
              rw [huncert_eq, x3cBasisUncertSubspace_orthogonal_mem_iff]; intro i hi
              change (targetV - w).ofLp i = 0
              rw [WithLp.ofLp_sub, Pi.sub_apply, sub_eq_zero,
                show targetV.ofLp i = targetV i from rfl, htarget_lt i hi]
              exact (x3c_exactCover_to_sum hC chooseCol (fun S hS k _ ↦ by
                simp only [chooseCol, hS, ↓reduceDIte]
                have := hcol_triple (idx ⟨S, hS⟩).1 (idx ⟨S, hS⟩).2 k
                rwa [hidx ⟨S, hS⟩] at this) ⟨i.1, hi⟩ (by omega)).symm
            exact (sub_add_cancel targetV w) ▸ Submodule.add_mem _
              (Submodule.mem_sup_left hu_mem) (Submodule.mem_sup_right <|
                Submodule.sum_mem _ fun S hS ↦
                  Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hS)))
        · rintro ⟨_, D, hDQ, hDcard, hDsuff⟩; refine ⟨hcan, ?_⟩
          rw [isSufficientDataset_convexHull_zero_submodule_iff _ htarget_in] at hDsuff
          obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hDsuff
          rw [huncert_eq, x3cBasisUncertSubspace_orthogonal_mem_iff] at hu
          obtain ⟨c, hcsum⟩ := Submodule.mem_span_finset'.mp hw
          let supp : EuclideanSpace ℝ (Fin d) → Finset (Fin n) :=
            fun q ↦ Finset.univ.filter fun i : Fin n ↦ q ⟨i.1, by omega⟩ ≠ 0
          refine exactCover_of_bounded_supp hcan D hDcard supp (fun q hq ↦ ?_) fun i ↦ ?_
          · obtain ⟨j, hj⟩ := hDQ hq; rw [hbv] at hj
            let j' := Fin.cast hlen_cols j; change colVec B j' = q at hj
            by_cases hjn : j'.1 < n
            · exact supp_singleton_bound (by omega) supp hjn
                (fun i ↦ hj ▸ hcol_unit j' hjn i) rfl
            · have hm_lt : j'.1 - n < m := by have := j'.2; omega
              have hj_eq : (⟨n + (j'.1 - n), by omega⟩ : Fin d) = j' := Fin.ext (by dsimp; omega)
              refine supp_triple_bound hcan (by omega) supp hm_lt (fun i ↦ ?_) rfl
              have hcj := hcol_triple (j'.1 - n) hm_lt i; rw [hj_eq] at hcj; rw [← hj, hcj]
          · have hwi : w ⟨i.1, by omega⟩ = 1 := by
              have hi_eq := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨i.1, by omega⟩) huw
              change u ⟨i.1, by omega⟩ + w ⟨i.1, by omega⟩ = targetV ⟨i.1, by omega⟩ at hi_eq
              rwa [hu ⟨i.1, by omega⟩ i.2, zero_add, htarget_lt ⟨i.1, by omega⟩ i.2] at hi_eq
            obtain ⟨q, hqD, hqi⟩ :=
              coord_eq_zero_of_span_zero (by dsimp only [inst, d, n]; omega) D c hcsum i hwi
            exact ⟨q, hqD, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hqi⟩⟩
  · simp only [reduceX3CToBasisSpaceCoverage, hcan, not_false_eq_true, ↓reduceIte]
    exact iff_of_false (fun h ↦ hcan h.1) noWitnessBasisSpaceCoverage_not_mem

/-- `reduceX3CToBasisSpaceCoverage` is computable in polynomial time under
`(encodeExactThreeCover, encodeBasisSpaceCoverage)`. -/
theorem computableInPolyTime_reduceX3CToBasisSpaceCoverage :
    ComputableInPolyTime encodeExactThreeCover encodeBasisSpaceCoverage
      reduceX3CToBasisSpaceCoverage := by
  let encP := encodeProdList encodeExactThreeCover unaryUnit
  let encQ := encodeProdList encP unaryUnit
  have hn := computableInPolyTime_numElts_exactThreeCover
  have hm := computableInPolyTime_numTriples_exactThreeCover
  have hd := (hn.prodMk hm).comp computableInPolyTime_add_unary
  have hnP : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.numElts) := pfst.comp hn
  have hdP : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.numElts + p.1.triples.length) :=
    pfst.comp hd
  have hnQ : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.1.numElts) := pfst.comp hnP
  have hjQ : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hIJsub : ComputableInPolyTime encQ encP (fun q ↦ (q.1.1, q.1.2 - q.1.1.numElts)) :=
    (pfst.comp pfst).prodMk ((hjQ.prodMk hnQ).comp computableInPolyTime_sub_unary)
  have hhit := ((peq psnd (hIJsub.comp computableInPolyTime_tripleA1)).or
    (peq psnd (hIJsub.comp computableInPolyTime_tripleA2))).or
    (peq psnd (hIJsub.comp computableInPolyTime_tripleA3))
  have hbcond := ComputableInPolyTime.ite ((hjQ.prodMk hnQ).comp computableInPolyTime_lt_unary)
    (peq psnd hjQ) (ComputableInPolyTime.ite ((psnd.prodMk hnQ).comp computableInPolyTime_lt_unary)
      hhit (peq psnd hjQ))
  have hbmat := papp (penc hd) (hd.build_flatMap_bool (papp (penc hdP) (hdP.build_flatMap_bool
    (pcell hbcond))))
  have hcmat := papp (penc hn) (hn.build_flatMap_bool (papp (penc hdP) (hdP.build_flatMap_bool
    (pcell (peq psnd hjQ)))))
  have htarg := papp (penc hd) (hd.build_flatMap_bool (pcell ((psnd.prodMk hnP).comp
    computableInPolyTime_lt_unary)))
  have hbud := penc ((hn.prodMk (pconst 3)).comp computableInPolyTime_div_unary)
  have hmain := papp (papp (papp (papp (penc hd) hbmat) hcmat) htarg) hbud
  have hcomb := ComputableInPolyTime.ite (computableInPolyTime_isCanonical_exactThreeCover.not.or
    ((peq hn (pconst 0)).not.and (peq hm (pconst 0))))
    (pbools (encodeBasisSpaceCoverage noWitnessBasisSpaceCoverage))
    (ComputableInPolyTime.ite (peq hn (pconst 0))
      (pbools (encodeBasisSpaceCoverage yesWitnessBasisSpaceCoverage)) hmain)
  refine hcomb.of_encode_eq fun I ↦ ?_
  by_cases hcanI : I.IsCanonical
  · by_cases hn0 : I.numElts = 0
    · simp only [reduceX3CToBasisSpaceCoverage, hcanI, not_true_eq_false, ↓reduceIte, hn0,
        decide_true, Bool.not_true, Bool.false_and, Bool.false_or, Bool.false_eq_true]
    · by_cases hm0 : I.triples.length = 0
      · simp only [reduceX3CToBasisSpaceCoverage, hcanI, not_true_eq_false, ↓reduceIte, hn0, hm0,
          decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_or]
      · simp only [reduceX3CToBasisSpaceCoverage, hcanI, not_true_eq_false, ↓reduceIte, hn0, hm0,
          encodeBasisSpaceCoverage_def, encodeIntMatrixUnary_def, decide_true, decide_false,
          Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_or, Bool.false_eq_true,
          x3cBasisMatrixCols_length, Function.comp_apply]
        congr 1; congr 1
        · congr 1
          · congr 1; congr 1; rw [x3cBasisMatrixCols, List.flatMap_map]
            refine list_range_flatMap_congr (I.numElts + I.triples.length) _ _ fun j hj ↦ ?_
            rw [encodeIntListUnary_def, List.length_map, List.length_range, List.flatMap_map]
            congr 1; refine list_range_flatMap_congr _ _ _ fun i _ ↦ ?_
            by_cases hjn : j < I.numElts
            · simp only [hjn, ↓reduceIte, decide_true]; exact encodeSignedUnary_ite (i = j)
            · have hsub : j - I.numElts < I.triples.length := by omega
              simp only [hjn, ↓reduceIte, decide_false, Bool.false_eq_true,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsub, Option.getD_some,
                tripleA1_of_lt hsub, tripleA2_of_lt hsub, tripleA3_of_lt hsub]
              by_cases hin : i < I.numElts
              · simp only [hin, ↓reduceIte, decide_true, decide_or3_eq]
                exact encodeSignedUnary_ite _
              · simp only [hin, ↓reduceIte, decide_false, Bool.false_eq_true]
                exact encodeSignedUnary_ite (i = j)
          · congr 1
            · simp [x3cBasisUncertCols]
            · rw [x3cBasisUncertCols, List.flatMap_map]
              exact list_range_flatMap_congr _ _ _ fun _ _ ↦ encodeIntListUnary_range_ite _ _
        · rw [encodeIntListUnary_range_ite]
  · simp only [reduceX3CToBasisSpaceCoverage, hcanI, not_false_eq_true, ↓reduceIte, decide_false,
      Bool.not_false, Bool.true_or]

/-- Poly-time many-one reduction from X3C to `basisSpaceCoverageLanguage`. -/
theorem polyTimeManyOneReducible_exactThreeCover_basisSpaceCoverage :
    Computability.PolyTimeManyOneReducible encodeExactThreeCover encodeBasisSpaceCoverage
      Computability.canonicalExactThreeCoverLanguage basisSpaceCoverageLanguage :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨reduceX3CToBasisSpaceCoverage, computableInPolyTime_reduceX3CToBasisSpaceCoverage,
      reduceX3CToBasisSpaceCoverage_mem_iff⟩

/-- **Unconditional $\mathrm{NP}$-hardness of `basisSpaceCoverageLanguage`** under
`encodeBasisSpaceCoverage` (standard Lean axioms). -/
theorem basisSpaceCoverageLanguage_isNPHard :
    Computability.IsNPHard encodeBasisSpaceCoverage basisSpaceCoverageLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible
    (Computability.polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_exactThreeCover_basisSpaceCoverage)

end BasisSpaceCoverageReduction

end Papers.arxiv_2602_15365
