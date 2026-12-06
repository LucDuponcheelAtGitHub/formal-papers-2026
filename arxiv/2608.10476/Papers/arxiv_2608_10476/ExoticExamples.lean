module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Marshall, "Finite Good Witnesses for
   Generalized Curve Projections at the Rectifiable Endpoint", arXiv:2608.10476,
   https://arxiv.org/abs/2608.10476v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2608_10476.Defs
public import Papers.arxiv_2608_10476.FoldStability

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Papers.arxiv_2608_10476.CurveProjections
import Papers.arxiv_2608_10476.DifferentialGeometry

/-!
# Exotic Examples: Anisotropic Distances, Bregman Folds, and Prescribed $C^2$ Graphs

This module formalizes the three families of exotic admissible curve projections in Section 5 of
`arXiv:2608.10476v1`, together with the reflected-pair counterexample to Peres--Schlag
transversality from Section 4.3.

## Main declarations

- `anisotropicSqDist`, `anisotropicDistanceFn`, `anisotropicDistanceFn_contDiff`,
  `anisotropicDistance_criticalSet`, `anisotropicDistance_isFoldNondegenerate`,
  `anisotropicDistance_isAdmissible`, `anisotropicDistance_badSet_subset_affineSubspace`:
  nonlinear anisotropic distance functionals, their hyperplane critical loci, fold
  non-degeneracy, admissibility, and `d - 2` exceptional parameter bound.
- `bregmanFn`, `bregmanFn_contDiff`, `bregmanFn_self`, `bregmanFn_pos_of_ne`,
  `bregman_criticalSet`, `bregman_isFoldNondegenerate`, `bregman_isAdmissible`:
  pinned Bregman functionals for $C^2$ potentials with positive-definite Hessians, strict
  positivity off the diagonal, pullback hyperplane critical loci, fold non-degeneracy, and
  admissibility.
- `prescribedSplit`, `prescribedSplit_apply`, `prescribedSplit_symm_apply`,
  `prescribedFoldFn`, `prescribedFoldFn_contDiff`, `prescribedFold_criticalSet`,
  `prescribedFold_isFoldNondegenerate`, `prescribedFold_isAdmissible`,
  `prescribedFold_badSet_subset_affineSubspace`, `prescribedFold_reflectedPair_eq`,
  `prescribedFold_not_isPeresSchlagOrderZero`, `prescribedFold_not_isPeresSchlagOrderZero_univ`:
  prescribed $C^2$ graph critical hypersurfaces, fold non-degeneracy, admissibility, exceptional
  parameter bound, and reflected-pair counterexample to Peres--Schlag transversality.

## Source correspondence

- `main.tex:1996–2003` (Section 4.3): `prescribedFold_reflectedPair_eq`.
- `main.tex:2051–2293` (`prop:generalizeddistancestability-esoteric`,
  `cor:generalizeddistanceexceptionalset-esoteric`): `anisotropicSqDist`, `anisotropicDistanceFn`,
  `anisotropicDistanceFn_contDiff`, `anisotropicDistance_criticalSet`,
  `anisotropicDistance_isFoldNondegenerate`, `anisotropicDistance_isAdmissible`,
  `anisotropicDistance_badSet_subset_affineSubspace`.
- `main.tex:2319–2554` (`prop:bregmanfold-esoteric`): `bregmanFn`, `bregmanFn_contDiff`,
  `bregmanFn_self`, `bregmanFn_pos_of_ne`, `bregman_criticalSet`,
  `bregman_isFoldNondegenerate`, `bregman_isAdmissible`.
- `main.tex:3527–3705` (`prop:prescribedfoldhypersurface-esoteric`,
  `cor:prescribedfoldexceptionalset-esoteric`): `prescribedSplit`, `prescribedFoldFn`,
  `prescribedFold_criticalSet`, `prescribedFold_isFoldNondegenerate`,
  `prescribedFold_isAdmissible`, `prescribedFold_badSet_subset_affineSubspace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_10476

open MeasureTheory Set Filter
open scoped ContDiff Matrix RealInnerProductSpace Topology

/-! ### Shared hyperplane linear algebra and fold transversality helpers -/

section HyperplaneEncoding

private lemma hasFDerivAt_mul_of_continuousAt_of_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G₁ G₂ : E → ℝ} {L₂ : E →L[ℝ] ℝ} {x : E}
    (hG₁ : ContinuousAt G₁ x) (hG₂ : HasFDerivAt G₂ L₂ x) (hzero : G₂ x = 0) :
    HasFDerivAt (fun z => G₁ z * G₂ z) (G₁ x • L₂) x := by
  have hdiff : Tendsto (fun z => G₁ z - G₁ x) (𝓝 x) (𝓝 0) := by
    simpa [sub_self] using hG₁.tendsto.sub_const (G₁ x)
  have hlo : (fun z => G₁ z - G₁ x) =o[𝓝 x] (fun _ => (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 hdiff
  have hbig : G₂ =O[𝓝 x] (fun z => ‖z - x‖) := by
    simpa [hzero] using hG₂.isBigO_sub.norm_right
  have h1 : (fun z => (G₁ z - G₁ x) * G₂ z) =o[𝓝 x] (fun z => z - x) := by
    have h1n : (fun z => (G₁ z - G₁ x) * G₂ z) =o[𝓝 x] (fun z => ‖z - x‖) := by
      simpa [one_mul] using hlo.mul_isBigO hbig
    exact h1n.trans_isBigO (Asymptotics.isBigO_refl (fun z => z - x) (𝓝 x)).norm_left
  have h2 : (fun z => G₁ x * (G₂ z - G₂ x - L₂ (z - x))) =o[𝓝 x] (fun z => z - x) :=
    hG₂.isLittleO.const_mul_left (G₁ x)
  rw [hasFDerivAt_iff_isLittleO]
  refine (h1.add h2).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only [smul_apply, smul_eq_mul, hzero, mul_zero, sub_zero]
  ring

private lemma isFoldNondegenerateAt_of_ker_span_singleton {d : ℕ} {φ : Fin d → Euc d → ℝ}
    {x u : Euc d} (hrk : Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (canonicalEncoding φ) x).toLinearMap) = d - 1)
    (hker : LinearMap.ker (fderiv ℝ (canonicalEncoding φ) x).toLinearMap =
      Submodule.span ℝ {u})
    (hderiv : fderiv ℝ (jacobianDet φ) x u ≠ 0) :
    IsFoldNondegenerateAt φ x := by
  rw [isFoldNondegenerateAt_iff]
  refine ⟨hrk, fun v hv_ker hv0 => ?_⟩
  rw [hker, Submodule.mem_span_singleton] at hv_ker
  obtain ⟨r, rfl⟩ := hv_ker
  have hr0 : r ≠ 0 := fun h => hv0 (by simp [h])
  rw [map_smul, smul_eq_mul]
  exact mul_ne_zero hr0 hderiv

private lemma linearIndependent_sub_ne {d : ℕ} (hd : 1 ≤ d) {ξ : Fin d → Euc d}
    (hξ : AffineIndependent ℝ ξ) :
    LinearIndependent ℝ (fun i : {i : Fin d // i ≠ ⟨0, hd⟩} => ξ ⟨0, hd⟩ - ξ i.1) := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hfun : (fun i : {i : Fin d // i ≠ i₀} => ξ i₀ - ξ i.1) =
      fun i => -(ξ i.1 -ᵥ ξ i₀) := funext fun i => by simp [vsub_eq_sub]
  rw [hfun]
  exact ((affineIndependent_iff_linearIndependent_vsub ℝ ξ i₀).mp hξ).map'
    (-LinearMap.id) (LinearMap.ker_eq_bot.mpr neg_injective)

private lemma exists_unit_mem_orthogonal_vectorSpan {d : ℕ} (hd : 1 ≤ d)
    {ξ : Fin d → Euc d} (hξ : AffineIndependent ℝ ξ) :
    ∃ n : Euc d, n ∈ (vectorSpan ℝ (Set.range ξ))ᗮ ∧ ‖n‖ = 1 := by
  have hrankL : Module.finrank ℝ (vectorSpan ℝ (Set.range ξ)) = d - 1 :=
    hξ.finrank_vectorSpan (by rw [Fintype.card_fin]; omega)
  have hsum := (vectorSpan ℝ (Set.range ξ)).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin, hrankL] at hsum
  have hne : (vectorSpan ℝ (Set.range ξ))ᗮ ≠ ⊥ := by
    rw [ne_eq, ← Submodule.finrank_eq_zero]; omega
  obtain ⟨u, huL, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(‖u‖)⁻¹ • u, Submodule.smul_mem _ _ huL, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]

private lemma vectorSpan_eq_orthogonal_span_unit {d : ℕ} (hd : 1 ≤ d)
    {ξ : Fin d → Euc d} (hξ : AffineIndependent ℝ ξ)
    {n : Euc d} (hn_mem : n ∈ (vectorSpan ℝ (Set.range ξ))ᗮ) (hn_norm : ‖n‖ = 1) :
    vectorSpan ℝ (Set.range ξ) = (Submodule.span ℝ {n})ᗮ ∧
      (vectorSpan ℝ (Set.range ξ))ᗮ = Submodule.span ℝ {n} := by
  have hrankL : Module.finrank ℝ (vectorSpan ℝ (Set.range ξ)) = d - 1 :=
    hξ.finrank_vectorSpan (by rw [Fintype.card_fin]; omega)
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn_norm
  have hspan_n : Module.finrank ℝ (Submodule.span ℝ {n}) = 1 := finrank_span_singleton hn0
  have hsum_L := (vectorSpan ℝ (Set.range ξ)).finrank_add_finrank_orthogonal
  have hsum_n := (Submodule.span ℝ {n}).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin, hrankL] at hsum_L
  rw [finrank_euclideanSpace_fin, hspan_n] at hsum_n
  have hle₁ : vectorSpan ℝ (Set.range ξ) ≤ (Submodule.span ℝ {n})ᗮ := fun v hv =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (Submodule.inner_right_of_mem_orthogonal hv hn_mem)
  have hle₂ : Submodule.span ℝ {n} ≤ (vectorSpan ℝ (Set.range ξ))ᗮ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hn_mem)
  exact ⟨Submodule.eq_of_le_of_finrank_eq hle₁ (by omega),
    (Submodule.eq_of_le_of_finrank_eq hle₂ (by rw [hspan_n]; omega)).symm⟩

private lemma vectorSpan_eq_span_sub_ne {d : ℕ} (hd : 1 ≤ d)
    {ξ : Fin d → Euc d} (hξ : AffineIndependent ℝ ξ) :
    vectorSpan ℝ (Set.range ξ) =
      Submodule.span ℝ (Set.range fun i : {i : Fin d // i ≠ ⟨0, hd⟩} => ξ ⟨0, hd⟩ - ξ i.1) := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hle : Submodule.span ℝ (Set.range fun i : {i : Fin d // i ≠ i₀} => ξ i₀ - ξ i.1) ≤
      vectorSpan ℝ (Set.range ξ) := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact vsub_mem_vectorSpan ℝ (Set.mem_range_self i₀) (Set.mem_range_self i.1))
  have hcard : Fintype.card {i : Fin d // i ≠ i₀} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
  have hrank_span : Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun i : {i : Fin d // i ≠ i₀} => ξ i₀ - ξ i.1)) = d - 1 := by
    rw [finrank_span_eq_card (linearIndependent_sub_ne hd hξ), hcard]
  have hrank_vec : Module.finrank ℝ (vectorSpan ℝ (Set.range ξ)) = d - 1 :=
    hξ.finrank_vectorSpan (by rw [Fintype.card_fin]; omega)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank_span, hrank_vec])).symm

private lemma mem_affineSpan_iff_inner_sub_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {ξ : Fin d → Euc d} (hξ : AffineIndependent ℝ ξ)
    {n : Euc d} (hn_mem : n ∈ (vectorSpan ℝ (Set.range ξ))ᗮ) (hn_norm : ‖n‖ = 1) (y : Euc d) :
    y ∈ (affineSpan ℝ (Set.range ξ) : Set (Euc d)) ↔ ⟪y - ξ ⟨0, hd⟩, n⟫ = 0 := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hi₀ : ξ i₀ ∈ affineSpan ℝ (Set.range ξ) :=
    subset_affineSpan ℝ (Set.range ξ) (Set.mem_range_self i₀)
  constructor
  · intro hy
    have hv : y -ᵥ ξ i₀ ∈ vectorSpan ℝ (Set.range ξ) := by
      rw [← direction_affineSpan ℝ (Set.range ξ)]
      exact AffineSubspace.vsub_mem_direction hy hi₀
    exact Submodule.inner_right_of_mem_orthogonal hv hn_mem
  · intro hinner
    have hv : y - ξ i₀ ∈ (Submodule.span ℝ {n})ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hinner
    rw [← (vectorSpan_eq_orthogonal_span_unit hd hξ hn_mem hn_norm).1,
      ← direction_affineSpan ℝ (Set.range ξ), ← vsub_eq_sub] at hv
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hi₀ y).mp hv

private noncomputable def affineDiffCLM {d : ℕ} (ξ : Fin d → Euc d) (w : Fin d → ℝ)
    (y : Euc d) : Euc d →L[ℝ] Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => w j • innerSL ℝ (y - ξ j))

private lemma affineDiffCLM_apply {d : ℕ} (ξ : Fin d → Euc d) (w : Fin d → ℝ)
    (y v : Euc d) (j : Fin d) :
    affineDiffCLM ξ w y v j = w j * ⟪y - ξ j, v⟫ :=
  rfl

private lemma affineDiffCLM_toMatrix {d : ℕ} (ξ : Fin d → Euc d) (w : Fin d → ℝ) (y : Euc d) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (affineDiffCLM ξ w y).toLinearMap =
      Matrix.of fun i k => w i * (y - ξ i) k := by
  ext i k
  rw [LinearMap.toMatrix_apply, Matrix.of_apply]
  change (EuclideanSpace.basisFun (Fin d) ℝ).repr
      (affineDiffCLM ξ w y (EuclideanSpace.basisFun (Fin d) ℝ k)) i = w i * (y - ξ i) k
  rw [EuclideanSpace.basisFun_repr, affineDiffCLM_apply, real_inner_comm,
    ← (EuclideanSpace.basisFun (Fin d) ℝ).repr_apply_apply (y - ξ i) k,
    EuclideanSpace.basisFun_repr]

private lemma affineDiffCLM_det {d : ℕ} (hd : 1 ≤ d) {ξ : Fin d → Euc d}
    (hξ : AffineIndependent ℝ ξ) {n : Euc d}
    (hn_mem : n ∈ (vectorSpan ℝ (Set.range ξ))ᗮ) (hn_norm : ‖n‖ = 1) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (w : Fin d → ℝ) (y : Euc d),
      LinearMap.det (affineDiffCLM ξ w y).toLinearMap =
        c * (∏ j, w j) * ⟪y - ξ ⟨0, hd⟩, n⟫ := by
  let i₀ : Fin d := ⟨0, hd⟩
  let B₀ : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i k => if i = i₀ then n k else (ξ i₀ - ξ i) k
  have hB₀_li : LinearIndependent ℝ B₀.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    let v : Euc d := ∑ i, a i • (EuclideanSpace.equiv (Fin d) ℝ).symm (B₀.row i)
    have hv0 : v = 0 := by ext k; simpa [v] using congrFun ha k
    have hv_inner : ⟪v, n⟫ = a i₀ := by
      have hn_sq : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn_norm, one_pow]
      have hterm : ∀ i : Fin d, ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (B₀.row i), n⟫ =
          if i = i₀ then 1 else 0 := fun i => by
        by_cases hi : i = i₀
        · subst hi; simpa [B₀] using hn_sq
        · have hmem : (EuclideanSpace.equiv (Fin d) ℝ).symm (B₀.row i) = ξ i₀ - ξ i := by
            ext k; simp [B₀, hi]
          rw [hmem, ite_eq_right_iff.mpr fun h => (hi h).elim]
          exact Submodule.inner_right_of_mem_orthogonal
            (vsub_mem_vectorSpan ℝ (Set.mem_range_self i₀) (Set.mem_range_self i)) hn_mem
      simp only [v, sum_inner, real_inner_smul_left, hterm, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have ha0 : a i₀ = 0 := by rw [← hv_inner, hv0, inner_zero_left]
    have hsum_sub : ∑ i : {i : Fin d // i ≠ i₀}, a i.1 • (ξ i₀ - ξ i.1) = 0 := by
      rw [← hv0]; dsimp only [v]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀, ha0, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun i _ => congrArg (a i.1 • ·) ?_
      ext k; simp [B₀, i.2]
    have ha_sub := (Fintype.linearIndependent_iff.mp (linearIndependent_sub_ne hd hξ))
      (fun i => a i.1) hsum_sub
    intro i
    by_cases hi : i = i₀
    · exact hi ▸ ha0
    · exact ha_sub ⟨i, hi⟩
  have hB₀_det : B₀.det ≠ 0 := by
    have hcol : LinearIndependent ℝ B₀ᵀ.col := by simpa [Matrix.col_transpose] using hB₀_li
    have hinj : Function.Injective B₀ᵀ.mulVecLin := Matrix.mulVec_injective_iff.mpr hcol
    have hne : LinearMap.det B₀ᵀ.mulVecLin ≠ 0 := by
      rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
      exact hinj
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin', Matrix.det_transpose] at hne
    exact hne
  refine ⟨B₀.det, hB₀_det, fun w y => ?_⟩
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, affineDiffCLM_toMatrix]
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k => (y - ξ i) k
  have hrow_scale : (Matrix.of fun i k => w i * (y - ξ i) k).det = (∏ j, w j) * M.det := by
    simpa [M] using Matrix.det_mul_column w M
  let v : Euc d := y - ξ i₀
  let B : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i k => if i = i₀ then v k else (ξ i₀ - ξ i) k
  have hM_eq_B : M.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => if i = i₀ then 0 else 1) i₀
      (ite_eq_left_iff.mpr fun h => (h rfl).elim) fun i k => ?_
    by_cases hi : i = i₀
    · subst hi; simp [M, B, v]
    · simp only [M, B, v, hi, ↓reduceIte, one_mul, Matrix.of_apply, PiLp.sub_apply]; ring
  let vperp : Euc d := v - ⟪v, n⟫ • n
  have hvperp_mem : vperp ∈ vectorSpan ℝ (Set.range ξ) := by
    rw [(vectorSpan_eq_orthogonal_span_unit hd hξ hn_mem hn_norm).1]
    refine Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_
    have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn_norm, one_pow]
    rw [inner_sub_left, real_inner_smul_left, hnn, mul_one, sub_self]
  have hperp_det : (B₀.updateRow i₀ (fun k => vperp k)).det = 0 := by
    rw [vectorSpan_eq_span_sub_ne hd hξ, Submodule.mem_span_range_iff_exists_fun] at hvperp_mem
    obtain ⟨c, hc⟩ := hvperp_mem
    change ∑ i : {i : Fin d // i ≠ i₀}, c i • (ξ i₀ - ξ i.1) = vperp at hc
    refine Matrix.det_eq_zero_of_not_linearIndependent_rows fun hli => ?_
    let a : Fin d → ℝ := fun i => if h : i = i₀ then -1 else c ⟨i, h⟩
    have ha_sum : ∑ i : Fin d, a i • (B₀.updateRow i₀ (fun k => vperp k)).row i = 0 := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
      have h0 : a i₀ = -1 := by simp [a]
      have hrow0 : (B₀.updateRow i₀ (fun k => vperp k)) i₀ k = vperp k :=
        congrFun Matrix.updateRow_self k
      have hrest : ∑ i : {i : Fin d // i ≠ i₀},
          a i.1 * (B₀.updateRow i₀ (fun k => vperp k)) i.1 k =
          ∑ i : {i : Fin d // i ≠ i₀}, c i * (ξ i₀ - ξ i.1) k :=
        Finset.sum_congr rfl fun i _ => by simp [a, i.2, B₀]
      have hck := congrArg (fun z : Euc d => z k) hc
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hck
      rw [h0, hrow0, hrest]
      linarith
    have ha0 := (Fintype.linearIndependent_iff.mp hli) a ha_sum i₀
    simp [a] at ha0
  have hB_split : B = B₀.updateRow i₀ (fun k => v k) := by
    ext i k
    by_cases hi : i = i₀
    · subst hi; simp [B, Matrix.updateRow_self]
    · simp [B, B₀, hi, Matrix.updateRow_ne]
  have hv_decomp : (fun k => v k) = ⟪v, n⟫ • (fun k => n k) + (fun k => vperp k) := by
    ext k; simp [vperp]
  have hB₀_eq : B₀.updateRow i₀ (fun k => n k) = B₀ := by
    ext i k
    by_cases hi : i = i₀
    · subst hi; simp [B₀, Matrix.updateRow_self]
    · simp [Matrix.updateRow_ne hi]
  have hB_det : B.det = B₀.det * ⟪v, n⟫ := by
    rw [hB_split, hv_decomp, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hperp_det,
      add_zero, hB₀_eq]
    ring
  rw [hrow_scale, hM_eq_B, hB_det]
  ring

private lemma affineDiffCLM_ker_and_finrank_range {d : ℕ} (hd : 1 ≤ d)
    {ξ : Fin d → Euc d} (hξ : AffineIndependent ℝ ξ)
    {n : Euc d} (hn_mem : n ∈ (vectorSpan ℝ (Set.range ξ))ᗮ) (hn_norm : ‖n‖ = 1)
    {w : Fin d → ℝ} (hw : ∀ j, w j ≠ 0) {y : Euc d}
    (hy : y ∈ (affineSpan ℝ (Set.range ξ) : Set (Euc d))) :
    LinearMap.ker (affineDiffCLM ξ w y).toLinearMap = Submodule.span ℝ {n} ∧
      Module.finrank ℝ (LinearMap.range (affineDiffCLM ξ w y).toLinearMap) = d - 1 := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hker : LinearMap.ker (affineDiffCLM ξ w y).toLinearMap = Submodule.span ℝ {n} := by
    rw [← (vectorSpan_eq_orthogonal_span_unit hd hξ hn_mem hn_norm).2]
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    constructor
    · intro hv u hu
      have hzero : ∀ j : Fin d, ⟪y - ξ j, v⟫ = 0 := fun j => by
        have hj : affineDiffCLM ξ w y v j = 0 := by
          simpa using congrArg (fun z : Euc d => z j) hv
        rw [affineDiffCLM_apply] at hj
        exact (mul_eq_zero.mp hj).resolve_left (hw j)
      rw [vectorSpan_eq_span_sub_ne hd hξ, Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨c, rfl⟩ := hu
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [real_inner_smul_left]
      have h1 : ξ i₀ - ξ i.1 = (y - ξ i.1) - (y - ξ i₀) := by abel
      rw [h1, inner_sub_left, hzero i.1, hzero i₀, sub_self, mul_zero]
    · intro hv
      ext j
      change affineDiffCLM ξ w y v j = 0
      rw [affineDiffCLM_apply]
      have hmem : y - ξ j ∈ vectorSpan ℝ (Set.range ξ) := by
        rw [← direction_affineSpan ℝ (Set.range ξ), ← vsub_eq_sub]
        exact AffineSubspace.vsub_mem_direction hy
          (subset_affineSpan ℝ (Set.range ξ) (Set.mem_range_self j))
      rw [hv _ hmem, mul_zero]
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn_norm
  have hsum := LinearMap.finrank_range_add_finrank_ker (affineDiffCLM ξ w y).toLinearMap
  rw [finrank_euclideanSpace_fin, hker, finrank_span_singleton hn0] at hsum
  exact ⟨hker, by omega⟩

private lemma affineDiff_encoding_props {d : ℕ} (hd : 1 ≤ d)
    {φ : Fin d → Euc d → ℝ} {ξ : Fin d → Euc d} (hξ : AffineIndependent ℝ ξ)
    {n : Euc d} (hn_mem : n ∈ (vectorSpan ℝ (Set.range ξ))ᗮ) (hn_norm : ‖n‖ = 1)
    (B : Euc d ≃L[ℝ] Euc d) (g : Euc d → Euc d) (w : Fin d → Euc d → ℝ)
    (hw_ne : ∀ j x, w j x ≠ 0) (hφ_diff : ∀ j x, DifferentiableAt ℝ (φ j) x)
    (hfderiv : ∀ j x v, fderiv ℝ (φ j) x v = w j x * ⟪g x - ξ j, B v⟫) :
    (criticalSet φ = g ⁻¹' (affineSpan ℝ (Set.range ξ) : Set (Euc d))) ∧
    (∀ x ∈ criticalSet φ,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (canonicalEncoding φ) x).toLinearMap) = d - 1 ∧
      LinearMap.ker (fderiv ℝ (canonicalEncoding φ) x).toLinearMap =
        Submodule.span ℝ {B.symm n}) ∧
    (∃ c : ℝ, c ≠ 0 ∧ ∀ x,
      jacobianDet φ x = c * (∏ j, w j x) * ⟪g x - ξ ⟨0, hd⟩, n⟫) := by
  have hfderiv_eq : ∀ x, (fderiv ℝ (canonicalEncoding φ) x).toLinearMap =
      (affineDiffCLM ξ (fun j => w j x) (g x)).toLinearMap.comp B.toLinearMap := fun x => by
    ext v j
    change fderiv ℝ (canonicalEncoding φ) x v j =
      affineDiffCLM ξ (fun j => w j x) (g x) (B v) j
    rw [fderiv_canonicalEncoding_apply (fun j => hφ_diff j x) j, hfderiv j x v,
      affineDiffCLM_apply]
  obtain ⟨c₀, hc₀, hdet_base⟩ := affineDiffCLM_det hd hξ hn_mem hn_norm
  have hBdet : LinearMap.det B.toLinearMap ≠ 0 := by
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]
    exact LinearMap.ker_eq_bot.mpr B.injective
  have hdet_eq : ∀ x, jacobianDet φ x = (c₀ * LinearMap.det B.toLinearMap) *
      (∏ j, w j x) * ⟪g x - ξ ⟨0, hd⟩, n⟫ := fun x => by
    rw [jacobianDet_def, hfderiv_eq x, LinearMap.det_comp, hdet_base]; ring
  have hcrit : criticalSet φ = g ⁻¹' (affineSpan ℝ (Set.range ξ) : Set (Euc d)) := by
    ext x
    rw [mem_criticalSet_iff_jacobianDet_eq_zero hd, hdet_eq x, Set.mem_preimage,
      mem_affineSpan_iff_inner_sub_eq_zero hd hξ hn_mem hn_norm (g x)]
    have hprod_ne : (c₀ * LinearMap.det B.toLinearMap) * (∏ j, w j x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc₀ hBdet) (Finset.prod_ne_zero_iff.mpr fun j _ => hw_ne j x)
    simp [hprod_ne]
  refine ⟨hcrit, fun x hx => ?_, c₀ * LinearMap.det B.toLinearMap, mul_ne_zero hc₀ hBdet, hdet_eq⟩
  have hgx : g x ∈ (affineSpan ℝ (Set.range ξ) : Set (Euc d)) := by rwa [hcrit] at hx
  obtain ⟨hker, hrank⟩ :=
    affineDiffCLM_ker_and_finrank_range hd hξ hn_mem hn_norm (fun j => hw_ne j x) hgx
  refine ⟨?_, ?_⟩
  · rw [hfderiv_eq x, LinearMap.range_comp_of_range_eq_top _ B.toLinearEquiv.range, hrank]
  · rw [hfderiv_eq x]
    ext v
    change (affineDiffCLM ξ (fun j => w j x) (g x)).toLinearMap (B v) = 0 ↔
      v ∈ Submodule.span ℝ {B.symm n}
    rw [← LinearMap.mem_ker, hker, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, by apply B.injective; simpa [map_smul] using ha⟩,
      fun ⟨a, ha⟩ => ⟨a, by simp [← ha, map_smul]⟩⟩

end HyperplaneEncoding

/-! ### Section 5.1: Nonlinear Anisotropic Distance Functionals -/

section AnisotropicDistance

/-- Squared anisotropic distance `‖A (x - q)‖ ^ 2` relative to an invertible linear map `A`. -/
noncomputable def anisotropicSqDist {d : ℕ} (A : Euc d ≃L[ℝ] Euc d) (q x : Euc d) : ℝ :=
  ‖A (x - q)‖ ^ 2

/-- Definitional unfolding of `anisotropicSqDist`. -/
theorem anisotropicSqDist_def {d : ℕ} (A : Euc d ≃L[ℝ] Euc d) (q x : Euc d) :
    anisotropicSqDist A q x = ‖A (x - q)‖ ^ 2 :=
  rfl

/-- Nonlinear anisotropic distance functional `η (‖A (x - q)‖ ^ 2)`. -/
noncomputable def anisotropicDistanceFn {d : ℕ} (A : Euc d ≃L[ℝ] Euc d) (η : ℝ → ℝ)
    (q x : Euc d) : ℝ :=
  η (anisotropicSqDist A q x)

/-- Definitional unfolding of `anisotropicDistanceFn`. -/
theorem anisotropicDistanceFn_def {d : ℕ} (A : Euc d ≃L[ℝ] Euc d) (η : ℝ → ℝ) (q x : Euc d) :
    anisotropicDistanceFn A η q x = η (anisotropicSqDist A q x) :=
  rfl

private lemma anisotropicSqDist_contDiff {d : ℕ} (A : Euc d ≃L[ℝ] Euc d) (q : Euc d) :
    ContDiff ℝ 2 (anisotropicSqDist A q) := by
  change ContDiff ℝ 2 fun x => ‖A (x - q)‖ ^ 2
  exact (A.contDiff.comp ((contDiff_id (𝕜 := ℝ)).sub contDiff_const)).norm_sq ℝ

/-- `anisotropicDistanceFn A η q` is `C^2` on `Euc d` whenever `η` is `C^2` on `[0, ∞)`. -/
theorem anisotropicDistanceFn_contDiff {d : ℕ} (A : Euc d ≃L[ℝ] Euc d) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 η (Ici 0)) (q : Euc d) :
    ContDiff ℝ 2 (anisotropicDistanceFn A η q) := by
  rw [← contDiffOn_univ]
  exact hη.comp (anisotropicSqDist_contDiff A q).contDiffOn fun x _ => sq_nonneg _

private lemma fderiv_anisotropicDistanceFn {d : ℕ} (A : Euc d ≃L[ℝ] Euc d) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 η (Ici 0)) (q x v : Euc d) :
    fderiv ℝ (anisotropicDistanceFn A η q) x v =
      (2 * derivWithin η (Ici 0) (anisotropicSqDist A q x)) * ⟪A x - A q, A v⟫ := by
  have hsq_at : HasFDerivAt (anisotropicSqDist A q)
      (2 • (innerSL ℝ (A (x - q))).comp A.toContinuousLinearMap) x :=
    (A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const q)).norm_sq
  have hdiff_η : DifferentiableWithinAt ℝ η (Ici 0) (anisotropicSqDist A q x) :=
    (hη.differentiableOn (by norm_num)) _ (sq_nonneg _)
  have hcomp : HasFDerivAt (anisotropicDistanceFn A η q)
      (derivWithin η (Ici 0) (anisotropicSqDist A q x) •
        (2 • (innerSL ℝ (A (x - q))).comp A.toContinuousLinearMap)) x :=
    hdiff_η.hasDerivWithinAt.comp_hasFDerivAt x hsq_at
      (Eventually.of_forall fun z => sq_nonneg _)
  rw [hcomp.fderiv]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]
  rw [map_sub]
  ring

private lemma preimage_affineSpan_linearEquiv {d : ℕ} (A : Euc d ≃L[ℝ] Euc d)
    (q : Fin d → Euc d) :
    A ⁻¹' (affineSpan ℝ (Set.range (fun j => A (q j))) : Set (Euc d)) =
      (affineSpan ℝ (Set.range q) : Set (Euc d)) := by
  let f : Euc d →ᵃ[ℝ] Euc d := A.toLinearMap.toAffineMap
  have hmap : (affineSpan ℝ (Set.range q)).map f = affineSpan ℝ (Set.range (fun j => A (q j))) := by
    rw [AffineSubspace.map_span]
    congr 1; ext y; simp [f]
  ext x
  rw [Set.mem_preimage, ← hmap, SetLike.mem_coe, AffineSubspace.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ => A.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private lemma anisotropic_encoding_data {d : ℕ} (hd : 1 ≤ d) (A : Euc d ≃L[ℝ] Euc d)
    {η : ℝ → ℝ} (hη : ContDiffOn ℝ 2 η (Ici 0))
    (hη' : ∀ t ∈ Ici (0 : ℝ), derivWithin η (Ici 0) t ≠ 0)
    {q : Fin d → Euc d} (hq : AffineIndependent ℝ q) :
    ∃ n : Euc d, n ∈ (vectorSpan ℝ (Set.range (fun j => A (q j))))ᗮ ∧ ‖n‖ = 1 ∧
      let w : Fin d → Euc d → ℝ := fun j x =>
        2 * derivWithin η (Ici 0) (anisotropicSqDist A (q j) x)
      (criticalSet (fun j => anisotropicDistanceFn A η (q j)) =
        (affineSpan ℝ (Set.range q) : Set (Euc d))) ∧
      (∀ x ∈ criticalSet (fun j => anisotropicDistanceFn A η (q j)),
        Module.finrank ℝ (LinearMap.range
          (fderiv ℝ (canonicalEncoding (fun j => anisotropicDistanceFn A η (q j))) x).toLinearMap) =
          d - 1 ∧
        LinearMap.ker
          (fderiv ℝ (canonicalEncoding (fun j => anisotropicDistanceFn A η (q j))) x).toLinearMap =
          Submodule.span ℝ {A.symm n}) ∧
      (∃ c : ℝ, c ≠ 0 ∧ ∀ x, jacobianDet (fun j => anisotropicDistanceFn A η (q j)) x =
        c * (∏ j, w j x) * ⟪A x - A (q ⟨0, hd⟩), n⟫) := by
  let ξ : Fin d → Euc d := fun j => A (q j)
  have hξ : AffineIndependent ℝ ξ :=
    (A.toLinearEquiv.toAffineEquiv.affineIndependent_iff).mpr hq
  obtain ⟨n, hn_mem, hn_norm⟩ := exists_unit_mem_orthogonal_vectorSpan hd hξ
  let w : Fin d → Euc d → ℝ := fun j x =>
    2 * derivWithin η (Ici 0) (anisotropicSqDist A (q j) x)
  have hw_ne : ∀ j x, w j x ≠ 0 := fun j x => mul_ne_zero two_ne_zero (hη' _ (sq_nonneg _))
  have hdiff : ∀ j x, DifferentiableAt ℝ (anisotropicDistanceFn A η (q j)) x := fun j x =>
    ((anisotropicDistanceFn_contDiff A hη (q j)).differentiable (by norm_num)).differentiableAt
  obtain ⟨hcrit, hker, hdet⟩ := affineDiff_encoding_props hd hξ hn_mem hn_norm A
    (fun x => A x) w hw_ne hdiff fun j x v => fderiv_anisotropicDistanceFn A hη (q j) x v
  exact ⟨n, hn_mem, hn_norm, hcrit.trans (preimage_affineSpan_linearEquiv A q), hker, hdet⟩

/-- **Critical Set of Nonlinear Anisotropic Distance Functionals
(`prop:generalizeddistancestability-esoteric`)**: for an affinely independent `d`-tuple `q`,
the critical set equals the affine hyperplane `Aff(q)`. -/
theorem anisotropicDistance_criticalSet {d : ℕ} (hd : 1 ≤ d) (A : Euc d ≃L[ℝ] Euc d)
    {η : ℝ → ℝ} (hη : ContDiffOn ℝ 2 η (Ici 0))
    (hη' : ∀ t ∈ Ici (0 : ℝ), derivWithin η (Ici 0) t ≠ 0)
    {q : Fin d → Euc d} (hq : AffineIndependent ℝ q) :
    criticalSet (fun j => anisotropicDistanceFn A η (q j)) =
      (affineSpan ℝ (Set.range q) : Set (Euc d)) :=
  (anisotropic_encoding_data hd A hη hη' hq).choose_spec.2.2.1

/-- **Fold Non-Degeneracy of Nonlinear Anisotropic Distance Functionals
(`prop:generalizeddistancestability-esoteric`)**: every critical point is fold non-degenerate. -/
theorem anisotropicDistance_isFoldNondegenerate {d : ℕ} (hd : 1 ≤ d) (A : Euc d ≃L[ℝ] Euc d)
    {η : ℝ → ℝ} (hη : ContDiffOn ℝ 2 η (Ici 0))
    (hη' : ∀ t ∈ Ici (0 : ℝ), derivWithin η (Ici 0) t ≠ 0)
    {q : Fin d → Euc d} (hq : AffineIndependent ℝ q) :
    IsFoldNondegenerateOn Set.univ (fun j => anisotropicDistanceFn A η (q j)) := by
  let ξ : Fin d → Euc d := fun j => A (q j)
  have hξ : AffineIndependent ℝ ξ :=
    (A.toLinearEquiv.toAffineEquiv.affineIndependent_iff).mpr hq
  obtain ⟨n, hn_mem, hn_norm, hcrit, hker_rk, c, hc, hdet⟩ :=
    anisotropic_encoding_data hd A hη hη' hq
  let w : Fin d → Euc d → ℝ := fun j x =>
    2 * derivWithin η (Ici 0) (anisotropicSqDist A (q j) x)
  have hw_ne : ∀ j x, w j x ≠ 0 := fun j x => mul_ne_zero two_ne_zero (hη' _ (sq_nonneg _))
  have hη'_cont : ContinuousOn (derivWithin η (Ici 0)) (Ici 0) :=
    hη.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hw_cont : ∀ j, Continuous (w j) := fun j =>
    continuous_const.mul (hη'_cont.comp_continuous (anisotropicSqDist_contDiff A (q j)).continuous
      fun _ => sq_nonneg _)
  rw [isFoldNondegenerateOn_iff]
  intro x ⟨_, hx_crit⟩
  obtain ⟨hrk, hker⟩ := hker_rk x hx_crit
  refine isFoldNondegenerateAt_of_ker_span_singleton hrk hker ?_
  let G₁ : Euc d → ℝ := fun z => c * ∏ j, w j z
  let G₂ : Euc d → ℝ := fun z => ⟪A z - ξ ⟨0, hd⟩, n⟫
  let L₂ : Euc d →L[ℝ] ℝ := (innerSL ℝ n).comp A.toContinuousLinearMap
  have hG₁_cont : ContinuousAt G₁ x := (by fun_prop : Continuous G₁).continuousAt
  have hG₂_deriv : HasFDerivAt G₂ L₂ x := by
    have hsub : HasFDerivAt (fun z => A z - ξ ⟨0, hd⟩) A.toContinuousLinearMap x :=
      A.hasFDerivAt.sub_const _
    have hc_eq : (fun w => ⟪n, w⟫) ∘ (fun z => A z - ξ ⟨0, hd⟩) = G₂ := by
      ext z; simp [G₂, real_inner_comm]
    rw [← hc_eq]
    exact (innerSL ℝ n).hasFDerivAt.comp x hsub
  have hG₂_zero : G₂ x = 0 := by
    have hAx : A x ∈ (affineSpan ℝ (Set.range ξ) : Set (Euc d)) := by
      rw [hcrit, ← preimage_affineSpan_linearEquiv A q] at hx_crit
      exact hx_crit
    exact (mem_affineSpan_iff_inner_sub_eq_zero hd hξ hn_mem hn_norm (A x)).mp hAx
  have hJ_deriv := hasFDerivAt_mul_of_continuousAt_of_zero hG₁_cont hG₂_deriv hG₂_zero
  rw [show jacobianDet (fun j => anisotropicDistanceFn A η (q j)) = fun z => G₁ z * G₂ z from
      funext hdet, hJ_deriv.fderiv]
  simp only [smul_apply, smul_eq_mul, L₂, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, hn_norm, one_pow, mul_one, G₁]
  exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun j _ => hw_ne j x)

/-- **Admissibility of Nonlinear Anisotropic Distance Functionals
(`prop:generalizeddistancestability-esoteric`)**. -/
theorem anisotropicDistance_isAdmissible {d : ℕ} (hd : 1 ≤ d) (A : Euc d ≃L[ℝ] Euc d)
    {η : ℝ → ℝ} (hη : ContDiffOn ℝ 2 η (Ici 0))
    (hη' : ∀ t ∈ Ici (0 : ℝ), derivWithin η (Ici 0) t ≠ 0)
    {q : Fin d → Euc d} (hq : AffineIndependent ℝ q) :
    IsAdmissible (fun j => anisotropicDistanceFn A η (q j)) := by
  rw [isAdmissible_def]
  exact (anisotropicDistance_isFoldNondegenerate hd A hη hη' hq).isAdmissibleOn hd isOpen_univ
    (fun j => (anisotropicDistanceFn_contDiff A hη (q j)).contDiffOn)

/-- **Exceptional Parameters for Anisotropic Distances
(`cor:generalizeddistanceexceptionalset-esoteric`)**: for a Borel `1`-rectifiable set `E` with
`0 < μH[1] E`, the bad parameter set is contained in an affine subspace of dimension at most
`d - 2`. -/
theorem anisotropicDistance_badSet_subset_affineSubspace {d : ℕ} (hd : 2 ≤ d)
    (A : Euc d ≃L[ℝ] Euc d) {η : ℝ → ℝ} (hη : ContDiffOn ℝ 2 η (Ici 0))
    (hη' : ∀ t ∈ Ici (0 : ℝ), derivWithin η (Ici 0) t ≠ 0)
    {E : Set (Euc d)} (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E)
    (hpos : 0 < μH[1] E) :
    ∃ V : AffineSubspace ℝ (Euc d),
      (V : Set (Euc d)).Nonempty ∧
      badParameters (anisotropicDistanceFn A η) Set.univ E ⊆ (V : Set (Euc d)) ∧
      Module.finrank ℝ V.direction + 2 ≤ d :=
  badParameters_subset_affineSubspace hd (anisotropicDistanceFn A η) Set.univ
    (fun q _ => (anisotropicDistanceFn_contDiff A hη q).of_le (by norm_num))
    (fun q _ hq => anisotropicDistance_isAdmissible (by omega : 1 ≤ d) A hη hη' hq)
    hEm hEr hpos

end AnisotropicDistance

/-! ### Section 5.2.1: Bregman Folds from Strictly Convex Potentials -/

section BregmanFolds

/-- Pinned Bregman divergence functional `F x - F α - ⟪∇ F α, x - α⟫`. -/
noncomputable def bregmanFn {d : ℕ} (F : Euc d → ℝ) (α x : Euc d) : ℝ :=
  F x - F α - ⟪gradient F α, x - α⟫

/-- Definitional unfolding of `bregmanFn`. -/
theorem bregmanFn_def {d : ℕ} (F : Euc d → ℝ) (α x : Euc d) :
    bregmanFn F α x = F x - F α - ⟪gradient F α, x - α⟫ :=
  rfl

/-- `bregmanFn F α` is `C^2` whenever `F` is `C^2`. -/
theorem bregmanFn_contDiff {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F) (α : Euc d) :
    ContDiff ℝ 2 (bregmanFn F α) :=
  (hF.sub contDiff_const).sub
    (ContDiff.inner ℝ contDiff_const ((contDiff_id (𝕜 := ℝ)).sub contDiff_const))

/-- Vanishing of the pinned Bregman functional at its base point. -/
@[simp]
theorem bregmanFn_self {d : ℕ} (F : Euc d → ℝ) (α : Euc d) :
    bregmanFn F α α = 0 := by
  simp [bregmanFn]

/-- Strict positivity of `bregmanFn F α x` for `x ≠ α` when `F` is `C^2` with everywhere
positive-definite second derivative. -/
theorem bregmanFn_pos_of_ne {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {α x : Euc d} (hx : x ≠ α) :
    0 < bregmanFn F α x := by
  let y : Euc d := x - α
  have hy0 : y ≠ 0 := sub_ne_zero.mpr hx
  let ψ : ℝ → ℝ := fun t => F (α + t • y)
  have hψ_cd : ContDiff ℝ 2 ψ := hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hfderiv_cd : ContDiff ℝ 1 (fderiv ℝ F) := by
    rw [← contDiffOn_univ] at hF ⊢
    exact hF.fderiv_of_isOpen isOpen_univ (by norm_num)
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ F) := hfderiv_cd.differentiable one_ne_zero
  have hderiv_ψ : ∀ t : ℝ, deriv ψ t = fderiv ℝ F (α + t • y) y := fun t =>
    (hF_diff (α + t • y)).deriv_comp_add_smul
  have hderiv2_pos : ∀ t : ℝ, 0 < deriv (deriv ψ) t := fun t => by
    have hfun : deriv ψ = fun s => (fderiv ℝ F (α + s • y)) y := funext hderiv_ψ
    let g : Euc d → ℝ := fun z => fderiv ℝ F z y
    have hg_at : ∀ z, HasFDerivAt g
        ((ContinuousLinearMap.apply ℝ ℝ y).comp (fderiv ℝ (fderiv ℝ F) z)) z := fun z =>
      (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp z (hfderiv_diff z).hasFDerivAt
    rw [hfun]
    change 0 < deriv (fun s => g (α + s • y)) t
    rw [(hg_at (α + t • y)).differentiableAt.deriv_comp_add_smul, (hg_at (α + t • y)).fderiv]
    exact hF_pd (α + t • y) y hy0
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope ψ zero_lt_one hψ_cd.continuous.continuousOn
    (hψ_cd.differentiable (by norm_num)).differentiableOn
  have hlt : deriv ψ 0 < deriv ψ c := strictMono_of_deriv_pos hderiv2_pos hc.1
  have hψ0 : ψ 0 = F α := by simp [ψ]
  have hψ1 : ψ 1 = F x := by simp [ψ, y]
  have hd0 : deriv ψ 0 = ⟪gradient F α, x - α⟫ := by
    rw [hderiv_ψ 0, zero_smul, add_zero, inner_gradient_left]
  rw [hslope, hψ1, hψ0, sub_zero, div_one, hd0] at hlt
  rw [bregmanFn_def]
  linarith

private lemma fderiv_bregmanFn {d : ℕ} {F : Euc d → ℝ} (hF : Differentiable ℝ F) (α x v : Euc d) :
    fderiv ℝ (bregmanFn F α) x v = ⟪gradient F x - gradient F α, v⟫ := by
  have h1 : HasFDerivAt (fun z => F z - F α) (fderiv ℝ F x) x :=
    (hF x).hasFDerivAt.sub_const (F α)
  have h2 : HasFDerivAt (fun z => ⟪gradient F α, z - α⟫)
      ((innerSL ℝ (gradient F α)).comp (ContinuousLinearMap.id ℝ (Euc d))) x :=
    (innerSL ℝ (gradient F α)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const α)
  have hsub : HasFDerivAt (bregmanFn F α)
      (fderiv ℝ F x - (innerSL ℝ (gradient F α)).comp (ContinuousLinearMap.id ℝ (Euc d))) x :=
    (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  rw [hsub.fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, inner_sub_left, inner_gradient_left]

/-- **Critical Set of Bregman Folds (`prop:bregmanfold-esoteric`)**: when `j ↦ ∇ F (α j)` is
affinely independent, the critical set of `j ↦ bregmanFn F (α j)` equals the preimage of
`Aff {∇ F (α j)}` under `gradient F`. -/
theorem bregman_criticalSet {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    {α : Fin d → Euc d} (hα : AffineIndependent ℝ (fun j => gradient F (α j))) :
    criticalSet (fun j => bregmanFn F (α j)) =
      gradient F ⁻¹' (affineSpan ℝ (Set.range (fun j => gradient F (α j))) : Set (Euc d)) := by
  obtain ⟨n, hn_mem, hn_norm⟩ := exists_unit_mem_orthogonal_vectorSpan hd hα
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hdiff : ∀ j x, DifferentiableAt ℝ (bregmanFn F (α j)) x := fun j x =>
    ((bregmanFn_contDiff hF (α j)).differentiable (by norm_num)).differentiableAt
  exact (affineDiff_encoding_props hd hα hn_mem hn_norm
    (ContinuousLinearEquiv.refl ℝ (Euc d)) (gradient F) (fun _ _ => (1 : ℝ))
    (fun _ _ => one_ne_zero) hdiff fun j x v => by
      simpa using fderiv_bregmanFn hF_diff (α j) x v).1

/-- **Fold Non-Degeneracy of Bregman Functionals (`prop:bregmanfold-esoteric`)**: for a $C^2$
potential `F` with everywhere positive-definite Hessian and affinely independent dual points
`∇ F (α j)`, every critical point of the Bregman family is fold non-degenerate. -/
theorem bregman_isFoldNondegenerate {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {α : Fin d → Euc d} (hα : AffineIndependent ℝ (fun j => gradient F (α j))) :
    IsFoldNondegenerateOn Set.univ (fun j => bregmanFn F (α j)) := by
  let ξ : Fin d → Euc d := fun j => gradient F (α j)
  obtain ⟨n, hn_mem, hn_norm⟩ := exists_unit_mem_orthogonal_vectorSpan hd hα
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn_norm
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hfderiv_cd : ContDiff ℝ 1 (fderiv ℝ F) := by
    rw [← contDiffOn_univ] at hF ⊢
    exact hF.fderiv_of_isOpen isOpen_univ (by norm_num)
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ F) := hfderiv_cd.differentiable one_ne_zero
  have hdiff : ∀ j x, DifferentiableAt ℝ (bregmanFn F (α j)) x := fun j x =>
    ((bregmanFn_contDiff hF (α j)).differentiable (by norm_num)).differentiableAt
  obtain ⟨-, hker_rk, c, hc, hdet⟩ := affineDiff_encoding_props hd hα hn_mem hn_norm
    (ContinuousLinearEquiv.refl ℝ (Euc d)) (gradient F) (fun _ _ => (1 : ℝ))
    (fun _ _ => one_ne_zero) hdiff fun j x v => by
      simpa using fderiv_bregmanFn hF_diff (α j) x v
  rw [isFoldNondegenerateOn_iff]
  intro x ⟨_, hx_crit⟩
  obtain ⟨hrk, hker⟩ := hker_rk x hx_crit
  refine isFoldNondegenerateAt_of_ker_span_singleton hrk hker ?_
  have hJ_eq : jacobianDet (fun j => bregmanFn F (α j)) =
      fun z => c * (fderiv ℝ F z n - ⟪ξ ⟨0, hd⟩, n⟫) := by
    ext z
    rw [hdet z, Finset.prod_const_one, mul_one, inner_sub_left, inner_gradient_left]
  have hJ_deriv : HasFDerivAt (jacobianDet (fun j => bregmanFn F (α j)))
      (c • ((ContinuousLinearMap.apply ℝ ℝ n).comp (fderiv ℝ (fderiv ℝ F) x))) x := by
    rw [hJ_eq]
    exact (((ContinuousLinearMap.apply ℝ ℝ n).hasFDerivAt.comp x
      (hfderiv_diff x).hasFDerivAt).sub_const _).const_smul c
  rw [hJ_deriv.fderiv]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearEquiv.refl_symm]
  exact mul_ne_zero hc (hF_pd x n hn0).ne'

/-- **Admissibility of Bregman Folds (`prop:bregmanfold-esoteric`)**. -/
theorem bregman_isAdmissible {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {α : Fin d → Euc d} (hα : AffineIndependent ℝ (fun j => gradient F (α j))) :
    IsAdmissible (fun j => bregmanFn F (α j)) := by
  rw [isAdmissible_def]
  exact (bregman_isFoldNondegenerate hd hF hF_pd hα).isAdmissibleOn hd isOpen_univ
    (fun j => (bregmanFn_contDiff hF (α j)).contDiffOn)

end BregmanFolds

/-! ### Section 5.3: Prescribed Fold Hypersurfaces and Reflected Pairs -/

section PrescribedFold

/-- Canonical splitting `Euc d ≃L[ℝ] Euc (d - 1) × ℝ` separating the first `d - 1`
coordinates from the last coordinate (`1 ≤ d`). -/
noncomputable def prescribedSplit (d : ℕ) (hd : 1 ≤ d) : Euc d ≃L[ℝ] Euc (d - 1) × ℝ where
  toFun x := (WithLp.toLp 2 (fun i : Fin (d - 1) => x ⟨i.1, by omega⟩), x ⟨d - 1, by omega⟩)
  map_add' x y := Prod.ext (by ext i; simp) (by simp)
  map_smul' r x := Prod.ext (by ext i; simp) (by simp)
  invFun p := WithLp.toLp 2 (fun i : Fin d => if h : i.1 < d - 1 then p.1 ⟨i.1, h⟩ else p.2)
  left_inv x := by
    ext i
    have hi := i.isLt
    change (if h : i.1 < d - 1 then x ⟨i.1, by omega⟩ else x ⟨d - 1, by omega⟩) = x i
    split_ifs with h
    · exact congrArg x (Fin.ext rfl)
    · exact congrArg x (Fin.ext (by dsimp only; omega))
  right_inv p := by
    refine Prod.ext (by ext i; simp [i.isLt]) ?_
    simp
  continuous_toFun := by
    refine Continuous.prodMk ?_
      (EuclideanSpace.proj (⟨d - 1, by omega⟩ : Fin d) : Euc d →L[ℝ] ℝ).continuous
    exact (EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm.continuous.comp
      (continuous_pi fun i =>
        (EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin d) : Euc d →L[ℝ] ℝ).continuous)
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    by_cases h : i.1 < d - 1
    · have hcont : Continuous (fun p : Euc (d - 1) × ℝ => p.1 ⟨i.1, h⟩) :=
        (EuclideanSpace.proj (⟨i.1, h⟩ : Fin (d - 1)) : Euc (d - 1) →L[ℝ] ℝ).continuous.comp
          continuous_fst
      simpa [h] using hcont
    · simpa [h] using (continuous_snd : Continuous fun p : Euc (d - 1) × ℝ => p.2)

/-- Forward evaluation of `prescribedSplit`. -/
@[simp]
theorem prescribedSplit_apply (d : ℕ) (hd : 1 ≤ d) (x : Euc d) :
    prescribedSplit d hd x =
      (WithLp.toLp 2 (fun i : Fin (d - 1) => x ⟨i.1, by omega⟩), x ⟨d - 1, by omega⟩) :=
  rfl

/-- Coordinate evaluation of the inverse of `prescribedSplit`. -/
@[simp]
theorem prescribedSplit_symm_apply (d : ℕ) (hd : 1 ≤ d) (p : Euc (d - 1) × ℝ) (i : Fin d) :
    (prescribedSplit d hd).symm p i = if h : i.1 < d - 1 then p.1 ⟨i.1, h⟩ else p.2 :=
  rfl

/-- Family of prescribed-fold maps `φ_α^g(x', t) = ⟪α, x'⟫ + (t - g x') ^ 2`. -/
noncomputable def prescribedFoldFn {d : ℕ} (hd : 1 ≤ d) (g : Euc (d - 1) → ℝ)
    (α : Euc (d - 1)) (x : Euc d) : ℝ :=
  ⟪α, (prescribedSplit d hd x).1⟫ + ((prescribedSplit d hd x).2 - g (prescribedSplit d hd x).1) ^ 2

/-- Definitional unfolding of `prescribedFoldFn`. -/
theorem prescribedFoldFn_def {d : ℕ} (hd : 1 ≤ d) (g : Euc (d - 1) → ℝ)
    (α : Euc (d - 1)) (x : Euc d) :
    prescribedFoldFn hd g α x =
      ⟪α, (prescribedSplit d hd x).1⟫ +
        ((prescribedSplit d hd x).2 - g (prescribedSplit d hd x).1) ^ 2 :=
  rfl

/-- `prescribedFoldFn hd g α` is `C^2` whenever `g` is `C^2`. -/
theorem prescribedFoldFn_contDiff {d : ℕ} (hd : 1 ≤ d) {g : Euc (d - 1) → ℝ}
    (hg : ContDiff ℝ 2 g) (α : Euc (d - 1)) :
    ContDiff ℝ 2 (prescribedFoldFn hd g α) := by
  have h1 : ContDiff ℝ 2 (fun x : Euc d => (prescribedSplit d hd x).1) :=
    contDiff_fst.comp (prescribedSplit d hd).contDiff
  have h2 : ContDiff ℝ 2 (fun x : Euc d => (prescribedSplit d hd x).2) :=
    contDiff_snd.comp (prescribedSplit d hd).contDiff
  exact (ContDiff.inner ℝ contDiff_const h1).add ((h2.sub (hg.comp h1)).pow 2)

private noncomputable def prescribedCoeffEquiv {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → Euc (d - 1)} (hα : AffineIndependent ℝ α) :
    (Euc (d - 1) × ℝ) ≃L[ℝ] Euc d :=
  let i₀ : Fin d := ⟨0, hd⟩
  let C₀ : (Euc (d - 1) × ℝ) →L[ℝ] Euc d :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j =>
        (innerSL ℝ (α j)).comp (ContinuousLinearMap.fst ℝ (Euc (d - 1)) ℝ) +
          ContinuousLinearMap.snd ℝ (Euc (d - 1)) ℝ)
  have hdim : Module.finrank ℝ (Euc (d - 1) × ℝ) = Module.finrank ℝ (Euc d) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_self]
    omega
  have hinj : Function.Injective C₀.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x', s⟩ hp
    have hcoord : ∀ j : Fin d, ⟪α j, x'⟫ + s = 0 := fun j =>
      congrArg (fun z : Euc d => z j) hp
    have htop : vectorSpan ℝ (Set.range α) = ⊤ :=
      hα.vectorSpan_eq_top_of_card_eq_finrank_add_one
        (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]; omega)
    have hle : vectorSpan ℝ (Set.range α) ≤ (Submodule.span ℝ {x'})ᗮ := by
      rw [vectorSpan_eq_span_vsub_set_left ℝ (Set.mem_range_self i₀), Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
      dsimp only
      rw [vsub_eq_sub, inner_sub_right]
      have h1 := hcoord i₀
      have h2 := hcoord j
      rw [real_inner_comm] at h1 h2
      linarith
    have hx' : x' = 0 := by
      have hx_mem : x' ∈ (Submodule.span ℝ {x'})ᗮ := hle (htop ▸ Submodule.mem_top)
      have hsq : ‖x'‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_singleton _)) hx_mem
      simpa [norm_eq_zero] using hsq
    have hs : s = 0 := by simpa [hx'] using hcoord i₀
    exact Prod.ext hx' hs
  let e₀ : (Euc (d - 1) × ℝ) ≃ₗ[ℝ] Euc d := LinearEquiv.ofBijective C₀.toLinearMap
    ⟨hinj, (C₀.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  { toLinearEquiv := e₀
    continuous_toFun := C₀.continuous
    continuous_invFun := e₀.symm.toLinearMap.continuous_of_finiteDimensional }

private lemma prescribedCoeffEquiv_apply {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → Euc (d - 1)} (hα : AffineIndependent ℝ α)
    (p : Euc (d - 1) × ℝ) (j : Fin d) :
    prescribedCoeffEquiv hd hα p j = ⟪α j, p.1⟫ + p.2 :=
  rfl

private lemma prescribedFold_jacobian_data {d : ℕ} (hd : 1 ≤ d)
    {g : Euc (d - 1) → ℝ} (hg : ContDiff ℝ 2 g)
    {α : Fin d → Euc (d - 1)} (hα : AffineIndependent ℝ α) :
    ∃ c : ℝ, c ≠ 0 ∧
      (∀ x, jacobianDet (fun j => prescribedFoldFn hd g (α j)) x =
        c * (2 * ((prescribedSplit d hd x).2 - g (prescribedSplit d hd x).1))) ∧
      (∀ x, (prescribedSplit d hd x).2 = g (prescribedSplit d hd x).1 →
        Module.finrank ℝ (LinearMap.range (fderiv ℝ
          (canonicalEncoding (fun j => prescribedFoldFn hd g (α j))) x).toLinearMap) = d - 1 ∧
        LinearMap.ker (fderiv ℝ
          (canonicalEncoding (fun j => prescribedFoldFn hd g (α j))) x).toLinearMap =
          Submodule.span ℝ {(prescribedSplit d hd).symm (0, 1)}) := by
  let e := prescribedSplit d hd
  let C := prescribedCoeffEquiv hd hα
  let Ψ : Euc (d - 1) × ℝ → Euc (d - 1) × ℝ := fun p => (p.1, (p.2 - g p.1) ^ 2)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hH_eq : canonicalEncoding (fun j => prescribedFoldFn hd g (α j)) = ⇑C ∘ Ψ ∘ ⇑e := by
    ext x j
    simp [Ψ, prescribedFoldFn_def, C, prescribedCoeffEquiv_apply, e]
  have hΨ_deriv : ∀ p : Euc (d - 1) × ℝ, HasFDerivAt Ψ
      (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ (Euc (d - 1)) ℝ)
        ((2 * (p.2 - g p.1)) •
          (ContinuousLinearMap.snd ℝ (Euc (d - 1)) ℝ -
            (fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ (Euc (d - 1)) ℝ)))) p := fun p => by
    have hdiff_u : HasFDerivAt (fun q : Euc (d - 1) × ℝ => q.2 - g q.1)
        (ContinuousLinearMap.snd ℝ (Euc (d - 1)) ℝ -
          (fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ (Euc (d - 1)) ℝ)) p :=
      hasFDerivAt_snd.sub ((hg_diff p.1).hasFDerivAt.comp p hasFDerivAt_fst)
    have hpow' : HasFDerivAt (fun q : Euc (d - 1) × ℝ => (q.2 - g q.1) ^ 2)
        ((2 * (p.2 - g p.1)) •
          (ContinuousLinearMap.snd ℝ (Euc (d - 1)) ℝ -
            (fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ (Euc (d - 1)) ℝ))) p := by
      rw [show 2 * (p.2 - g p.1) = 2 • (p.2 - g p.1) ^ (2 - 1) by simp [nsmul_eq_mul]]
      exact hdiff_u.pow 2
    exact hasFDerivAt_fst.prodMk hpow'
  let M_lin : Euc d ≃ₗ[ℝ] Euc d := e.toLinearEquiv.trans C.toLinearEquiv
  have hM_det : LinearMap.det M_lin.toLinearMap ≠ 0 := by
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]
    exact LinearMap.ker_eq_bot.mpr M_lin.injective
  let b_prod : Module.Basis (Fin (d - 1) ⊕ Unit) ℝ (Euc (d - 1) × ℝ) :=
    (EuclideanSpace.basisFun (Fin (d - 1)) ℝ).toBasis.prod (Module.Basis.singleton Unit ℝ)
  have hΨ_det : ∀ p : Euc (d - 1) × ℝ,
      LinearMap.det (fderiv ℝ Ψ p).toLinearMap = 2 * (p.2 - g p.1) := fun p => by
    rw [(hΨ_deriv p).fderiv, ← LinearMap.det_toMatrix b_prod]
    let Dmat : Matrix (Fin (d - 1) ⊕ Unit) (Fin (d - 1) ⊕ Unit) ℝ :=
      Matrix.fromBlocks 1 0
        (Matrix.of fun _ j => -(2 * (p.2 - g p.1) *
          fderiv ℝ g p.1 (EuclideanSpace.basisFun (Fin (d - 1)) ℝ j)))
        (Matrix.of fun _ _ => 2 * (p.2 - g p.1))
    have hmat : LinearMap.toMatrix b_prod b_prod
        ((ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ (Euc (d - 1)) ℝ)
          ((2 * (p.2 - g p.1)) •
            (ContinuousLinearMap.snd ℝ (Euc (d - 1)) ℝ -
              (fderiv ℝ g p.1).comp
                (ContinuousLinearMap.fst ℝ (Euc (d - 1)) ℝ)))).toLinearMap) = Dmat := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
      · simp [b_prod, Dmat, Matrix.one_apply, EuclideanSpace.basisFun_repr]
      · simp [b_prod, Dmat]
      · simp only [b_prod, Dmat, Module.Basis.prod_repr_inr, Module.Basis.prod_apply_inl_fst,
          Module.Basis.prod_apply_inl_snd, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.prod_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
          Module.Basis.singleton_repr, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
          OrthonormalBasis.coe_toBasis]
        ring
      · simp [b_prod, Dmat]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_unique]
    simp
  have hfderiv_H : ∀ x, (fderiv ℝ
      (canonicalEncoding (fun j => prescribedFoldFn hd g (α j))) x).toLinearMap =
      C.toLinearMap.comp ((fderiv ℝ Ψ (e x)).toLinearMap.comp e.toLinearMap) := fun x => by
    have hcomp := (C.hasFDerivAt.comp x ((hΨ_deriv (e x)).comp x e.hasFDerivAt)).fderiv
    have heval : fderiv ℝ (canonicalEncoding (fun j => prescribedFoldFn hd g (α j))) x =
        C.toContinuousLinearMap.comp ((fderiv ℝ Ψ (e x)).comp e.toContinuousLinearMap) := by
      rw [hH_eq, hcomp, (hΨ_deriv (e x)).fderiv]
    rw [heval]; rfl
  refine ⟨LinearMap.det M_lin.toLinearMap, hM_det, fun x => ?_, fun x hx => ?_⟩
  · have hconj : (C.toLinearMap.comp ((fderiv ℝ Ψ (e x)).toLinearMap.comp e.toLinearMap)) =
        M_lin.toLinearMap.comp
          (e.symm.toLinearMap.comp ((fderiv ℝ Ψ (e x)).toLinearMap.comp e.toLinearMap)) := by
      ext v; simp [M_lin]
    rw [jacobianDet_def, hfderiv_H x, hconj, LinearMap.det_comp,
      show e.symm.toLinearMap.comp ((fderiv ℝ Ψ (e x)).toLinearMap.comp e.toLinearMap) =
        e.toLinearEquiv.symm.toLinearMap ∘ₗ (fderiv ℝ Ψ (e x)).toLinearMap ∘ₗ
          e.toLinearEquiv.symm.symm.toLinearMap from rfl,
      LinearMap.det_conj, hΨ_det (e x)]
  · have hsub0 : (e x).2 - g (e x).1 = 0 := sub_eq_zero.mpr hx
    have hΨ_zero : (fderiv ℝ Ψ (e x)).toLinearMap =
        LinearMap.inl ℝ (Euc (d - 1)) ℝ ∘ₗ LinearMap.fst ℝ (Euc (d - 1)) ℝ := by
      rw [(hΨ_deriv (e x)).fderiv]
      refine LinearMap.ext fun ⟨v₁, v₂⟩ => Prod.ext rfl ?_
      simp [hsub0]
    have hker : LinearMap.ker
        (fderiv ℝ (canonicalEncoding (fun j => prescribedFoldFn hd g (α j))) x).toLinearMap =
        Submodule.span ℝ {e.symm (0, 1)} := by
      rw [hfderiv_H x]; ext v
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        Submodule.mem_span_singleton]
      change C ((fderiv ℝ Ψ (e x)).toLinearMap (e v)) = 0 ↔ _
      rw [C.map_eq_zero_iff, hΨ_zero]
      simp only [LinearMap.coe_comp, LinearMap.fst_apply, Function.comp_apply,
        LinearMap.inl_apply, Prod.mk_eq_zero, and_true]
      refine ⟨fun hv1 => ⟨(e v).2, e.injective (by ext <;> simp [hv1])⟩, ?_⟩
      rintro ⟨r, rfl⟩; simp
    have hdim_ker : Module.finrank ℝ (Submodule.span ℝ {e.symm (0, 1)}) = 1 := by
      refine finrank_span_singleton fun h0 => ?_
      have h1 : (0, (1 : ℝ)) = 0 := by simpa using congrArg e h0
      simp at h1
    have hsum := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ (canonicalEncoding (fun j => prescribedFoldFn hd g (α j))) x).toLinearMap
    rw [finrank_euclideanSpace_fin, hker, hdim_ker] at hsum
    exact ⟨by omega, hker⟩

/-- **Critical Set of Prescribed Fold Hypersurface (`prop:prescribedfoldhypersurface-esoteric`)**:
for any $C^2$ function `g : Euc (d - 1) → ℝ` and affinely independent `α : Fin d → Euc (d - 1)`,
the critical set equals the graph `{x | (prescribedSplit d hd x).2 = g (prescribedSplit d hd x).1}`.
-/
theorem prescribedFold_criticalSet {d : ℕ} (hd : 1 ≤ d) {g : Euc (d - 1) → ℝ}
    (hg : ContDiff ℝ 2 g) {α : Fin d → Euc (d - 1)} (hα : AffineIndependent ℝ α) :
    criticalSet (fun j => prescribedFoldFn hd g (α j)) =
      {x : Euc d | (prescribedSplit d hd x).2 = g (prescribedSplit d hd x).1} := by
  obtain ⟨c, hc, hdet, -⟩ := prescribedFold_jacobian_data hd hg hα
  ext x
  rw [mem_criticalSet_iff_jacobianDet_eq_zero hd, hdet x, Set.mem_ofPred_eq]
  simp only [mul_eq_zero, hc, false_or, OfNat.ofNat_ne_zero, sub_eq_zero]

/-- **Fold Non-Degeneracy of Prescribed Fold Hypersurface
(`prop:prescribedfoldhypersurface-esoteric`)**. -/
theorem prescribedFold_isFoldNondegenerate {d : ℕ} (hd : 1 ≤ d) {g : Euc (d - 1) → ℝ}
    (hg : ContDiff ℝ 2 g) {α : Fin d → Euc (d - 1)} (hα : AffineIndependent ℝ α) :
    IsFoldNondegenerateOn Set.univ (fun j => prescribedFoldFn hd g (α j)) := by
  obtain ⟨c, hc, hdet, hdata⟩ := prescribedFold_jacobian_data hd hg hα
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  rw [isFoldNondegenerateOn_iff]
  intro x ⟨_, hx_crit⟩
  have hxg : (prescribedSplit d hd x).2 = g (prescribedSplit d hd x).1 := by
    rw [prescribedFold_criticalSet hd hg hα] at hx_crit
    exact hx_crit
  obtain ⟨hrk, hker⟩ := hdata x hxg
  refine isFoldNondegenerateAt_of_ker_span_singleton hrk hker ?_
  have hJ_eq : jacobianDet (fun j => prescribedFoldFn hd g (α j)) =
      fun z => (2 * c) * ((prescribedSplit d hd z).2 - g (prescribedSplit d hd z).1) := by
    ext z; rw [hdet z]; ring
  have hJ_deriv : HasFDerivAt (jacobianDet (fun j => prescribedFoldFn hd g (α j)))
      ((2 * c) • (ContinuousLinearMap.snd ℝ (Euc (d - 1)) ℝ -
        (fderiv ℝ g (prescribedSplit d hd x).1).comp
          (ContinuousLinearMap.fst ℝ (Euc (d - 1)) ℝ)).comp
        (prescribedSplit d hd).toContinuousLinearMap) x := by
    rw [hJ_eq]
    exact ((hasFDerivAt_snd.comp x (prescribedSplit d hd).hasFDerivAt).sub
      ((hg_diff _).hasFDerivAt.comp x
        (hasFDerivAt_fst.comp x (prescribedSplit d hd).hasFDerivAt))).const_smul (2 * c)
  rw [hJ_deriv.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, map_zero, sub_zero, smul_eq_mul]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hc) one_ne_zero

/-- **Admissibility of Prescribed Fold Hypersurface
(`prop:prescribedfoldhypersurface-esoteric`)**. -/
theorem prescribedFold_isAdmissible {d : ℕ} (hd : 1 ≤ d) {g : Euc (d - 1) → ℝ}
    (hg : ContDiff ℝ 2 g) {α : Fin d → Euc (d - 1)} (hα : AffineIndependent ℝ α) :
    IsAdmissible (fun j => prescribedFoldFn hd g (α j)) := by
  rw [isAdmissible_def]
  exact (prescribedFold_isFoldNondegenerate hd hg hα).isAdmissibleOn hd isOpen_univ
    (fun j => (prescribedFoldFn_contDiff hd hg (α j)).contDiffOn)

/-- **Exceptional Parameters for a Prescribed Fold (`cor:prescribedfoldexceptionalset-esoteric`)**:
for `2 ≤ d` and a Borel `1`-rectifiable set `E` with `0 < μH[1] E`, the bad parameters in
`Euc (d - 1)` lie in an affine subspace of dimension at most `d - 2`. -/
theorem prescribedFold_badSet_subset_affineSubspace {d : ℕ} (hd : 2 ≤ d)
    (g : Euc (d - 1) → ℝ) (hg : ContDiff ℝ 2 g)
    {E : Set (Euc d)} (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E)
    (hpos : 0 < μH[1] E) :
    ∃ V : AffineSubspace ℝ (Euc (d - 1)),
      (V : Set (Euc (d - 1))).Nonempty ∧
      badParameters (prescribedFoldFn (by omega : 1 ≤ d) g) Set.univ E ⊆
        (V : Set (Euc (d - 1))) ∧
      Module.finrank ℝ V.direction + 2 ≤ d :=
  badParameters_subset_affineSubspace hd (prescribedFoldFn (by omega : 1 ≤ d) g) Set.univ
    (fun α _ => (prescribedFoldFn_contDiff (by omega : 1 ≤ d) hg α).of_le (by norm_num))
    (fun α _ hα => prescribedFold_isAdmissible (by omega : 1 ≤ d) hg hα)
    hEm hEr hpos

/-- **Reflected-Pair Equality (Section 4.3, `main.tex:1996–2003`)**: distinct reflected points
`(x', g x' ± s)` (`s ≠ 0`) across the prescribed fold hypersurface have identical values under
`prescribedFoldFn hd g α` for every parameter `α`. -/
theorem prescribedFold_reflectedPair_eq {d : ℕ} (hd : 1 ≤ d) (g : Euc (d - 1) → ℝ)
    (x' : Euc (d - 1)) {s : ℝ} (hs : s ≠ 0) :
    let p₁ := (prescribedSplit d hd).symm (x', g x' + s)
    let p₂ := (prescribedSplit d hd).symm (x', g x' - s)
    p₁ ≠ p₂ ∧ ∀ α, prescribedFoldFn hd g α p₁ = prescribedFoldFn hd g α p₂ := by
  intro p₁ p₂
  constructor
  · intro heq
    have hprod := congrArg (prescribedSplit d hd) heq
    simp only [p₁, p₂, ContinuousLinearEquiv.apply_symm_apply, Prod.mk.injEq, true_and] at hprod
    exact hs (by linarith)
  · intro α
    simp only [prescribedFoldFn_def, p₁, p₂, ContinuousLinearEquiv.apply_symm_apply]
    ring

/-- **Prescribed Fold Counterexample to Peres--Schlag Transversality
(`subsec:peresschlagcomparison-genexample`, `main.tex:1996–2003`)**: if `K` contains a reflected
pair `(x', g x' ± s)` (`s ≠ 0`), then `prescribedFoldFn hd g` fails Peres--Schlag order-zero
transversality on `K` at every parameter `α`. -/
theorem prescribedFold_not_isPeresSchlagOrderZero {d : ℕ} (hd : 1 ≤ d) (g : Euc (d - 1) → ℝ)
    {K : Set (Euc d)} (x' : Euc (d - 1)) {s : ℝ} (hs : s ≠ 0)
    (hp₁ : (prescribedSplit d hd).symm (x', g x' + s) ∈ K)
    (hp₂ : (prescribedSplit d hd).symm (x', g x' - s) ∈ K) (α : Euc (d - 1)) :
    ¬ IsPeresSchlagOrderZero (prescribedFoldFn hd g) K α := by
  obtain ⟨hne, heq⟩ := prescribedFold_reflectedPair_eq hd g x' hs
  exact not_isPeresSchlagOrderZero_of_exists_distinct_eq ⟨_, hp₁, _, hp₂, hne, heq⟩

/-- Global form of `prescribedFold_not_isPeresSchlagOrderZero` on `Set.univ`. -/
theorem prescribedFold_not_isPeresSchlagOrderZero_univ {d : ℕ} (hd : 1 ≤ d) (g : Euc (d - 1) → ℝ)
    (α : Euc (d - 1)) :
    ¬ IsPeresSchlagOrderZero (prescribedFoldFn hd g) Set.univ α :=
  prescribedFold_not_isPeresSchlagOrderZero hd g 0 one_ne_zero (Set.mem_univ _) (Set.mem_univ _) α

end PrescribedFold

end Papers.arxiv_2608_10476
