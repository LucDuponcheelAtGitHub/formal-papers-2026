module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang, Francois Chin
   Po Shin, "A Unified Dual Framework for Sparse-Array Near-Field Beam Focusing With Spatial
   Interference Suppression", arXiv:2607.10764 (v1), https://arxiv.org/abs/2607.10764v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2607_10764.AdaptiveAlgorithms
public import Papers.arxiv_2607_10764.SupportSparsity

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Algebra.Polynomial.Roots

/-!
# Carathéodory–Toeplitz ULA Sparsity and Dual Algorithmic Specializations

This module formalizes the ULA Carathéodory–Toeplitz $K \le M$ sharpening of Section III-C
(Theorem 2 / Remark 3, lines 1620–1623) and the Section IV-A/B/C dual-specialization bridges
of `arXiv:2607.10764v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_10764.ulaSteeringVec`,
  `Papers.arxiv_2607_10764.isToeplitz_steeringOuterProd_ulaSteeringVec`,
  `Papers.arxiv_2607_10764.isToeplitz_steeringMomentMatrix_ulaSteeringVec`,
  `Papers.arxiv_2607_10764.exists_ula_atomic_eq_of_posSemidef_isToeplitz`,
  `Papers.arxiv_2607_10764.exists_ula_sparse_atomic_dual_optimal`,
  `Papers.arxiv_2607_10764.ula_three_point_subset_requires_three_atoms`.
- `Papers.arxiv_2607_10764.effectiveCovariance_normalized_zero_eq_spatialCovarianceMatrix`,
  `Papers.arxiv_2607_10764.isMax_beamLagrangian_normalized_zero_iff_mvdrWeight`,
  `Papers.arxiv_2607_10764.effectiveCovariance_add_atomic_eq_atomicPenalizedCovariance`,
  `Papers.arxiv_2607_10764.tendsto_effectiveCovariance_beamformer_lcmvWeight`.

## Source correspondence

Anchored to `_used_paper_TWC_FULL.tex`:
- Remark 3 (Section III-C, lines 1620–1623 & 1740):
  `ulaSteeringVec`, `isToeplitz_steeringOuterProd_ulaSteeringVec`,
  `isToeplitz_steeringMomentMatrix_ulaSteeringVec`,
  `exists_ula_atomic_eq_of_posSemidef_isToeplitz`, `exists_ula_sparse_atomic_dual_optimal`,
  `ula_three_point_subset_requires_three_atoms`.
- Sections IV-A/B/C (lines 2486–2598):
  `effectiveCovariance_normalized_zero_eq_spatialCovarianceMatrix`,
  `isMax_beamLagrangian_normalized_zero_iff_mvdrWeight`,
  `effectiveCovariance_add_atomic_eq_atomicPenalizedCovariance`,
  `tendsto_effectiveCovariance_beamformer_lcmvWeight`.

## Formalization Notes

None. The ULA Carathéodory–Toeplitz sharpening $K \le M$ holds unconditionally on the full
spatial-frequency circle `Circle` (`exists_ula_sparse_atomic_dual_optimal`) and for arbitrary
$M \times M$ positive semidefinite Toeplitz matrices
(`exists_ula_atomic_eq_of_posSemidef_isToeplitz`), while
`ula_three_point_subset_requires_three_atoms` demonstrates on a 3-point proper subset of `Circle`
($M = 2$) why full-torus / connected-arc structure is required when restricting the active domain.
-/

public section

namespace Papers.arxiv_2607_10764

open Filter MeasureTheory Matrix Polynomial Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Topology
/-! ### 5. ULA $K \le M$ Sharpening via Carathéodory–Toeplitz and Proper-Subset Sharpness -/

/-- Uniform linear array (ULA) Vandermonde steering vector $a_{\mathrm{ULA}}(z)_m = z^m$ for
spatial-frequency phase $z \in \mathbb{T}$ (`Circle`). -/
def ulaSteeringVec (M : ℕ) (z : Circle) : Fin M → ℂ := fun m ↦ (z : ℂ) ^ (m : ℕ)

theorem ulaSteeringVec_def (M : ℕ) (z : Circle) :
    ulaSteeringVec M z = fun m : Fin M ↦ (z : ℂ) ^ (m : ℕ) := by rfl

@[simp, grind =]
theorem ulaSteeringVec_apply (M : ℕ) (z : Circle) (m : Fin M) :
    ulaSteeringVec M z m = (z : ℂ) ^ (m : ℕ) := by rfl

/-- `ulaSteeringVec M` is continuous on `Circle`. -/
theorem continuous_ulaSteeringVec (M : ℕ) : Continuous (ulaSteeringVec M) :=
  continuous_pi fun m ↦ continuous_subtype_val.pow (m : ℕ)

/-- Every rank-one ULA steering outer product $a_{\mathrm{ULA}}(z) a_{\mathrm{ULA}}(z)^H$ is a
Toeplitz matrix. -/
theorem isToeplitz_steeringOuterProd_ulaSteeringVec (M : ℕ) (z : Circle) :
    (steeringOuterProd (ulaSteeringVec M z)).IsToeplitz := by
  intro i₁ j₁ i₂ j₂ hdiag
  simp only [steeringOuterProd_apply, ulaSteeringVec_apply, star_pow, RCLike.star_def,
    ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_pow]
  have hz1 : (z : ℂ) ^ (j₁ : ℕ) ≠ 0 := pow_ne_zero _ z.coe_ne_zero
  have hz2 : (z : ℂ) ^ (j₂ : ℕ) ≠ 0 := pow_ne_zero _ z.coe_ne_zero
  have hsum : (i₁ : ℕ) + (j₂ : ℕ) = (i₂ : ℕ) + (j₁ : ℕ) := by omega
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hz1 hz2, ← pow_add, ← pow_add, hsum]

/-- For any finite Borel measure $\mu$ on `Circle`, `steeringMomentMatrix (ulaSteeringVec M) μ` is
Toeplitz and positive semidefinite. -/
theorem isToeplitz_steeringMomentMatrix_ulaSteeringVec (M : ℕ) (μ : Measure Circle)
    [IsFiniteMeasure μ] :
    (steeringMomentMatrix (ulaSteeringVec M) μ).IsToeplitz ∧
      (steeringMomentMatrix (ulaSteeringVec M) μ).PosSemidef := by
  refine ⟨fun i₁ j₁ i₂ j₂ hdiag ↦ ?_, posSemidef_steeringMomentMatrix fun i j ↦ ?_⟩
  · simp only [steeringMomentMatrix_apply]; congr 1; ext z
    simpa only [steeringOuterProd_apply] using
      isToeplitz_steeringOuterProd_ulaSteeringVec M z i₁ j₁ i₂ j₂ hdiag
  · have hcont : Continuous (fun z : Circle ↦ ulaSteeringVec M z i * star (ulaSteeringVec M z j)) :=
      ((continuous_apply i).comp (continuous_ulaSteeringVec M)).mul
        (continuous_star.comp ((continuous_apply j).comp (continuous_ulaSteeringVec M)))
    simpa [IntegrableOn] using hcont.continuousOn.integrableOn_compact isCompact_univ

private theorem exists_dedup_ula_atoms {M r : ℕ} {T : Matrix (Fin M) (Fin M) ℂ}
    (w : Fin r → ℝ) (z : Fin r → Circle) (hw : ∀ s, 0 ≤ w s)
    (hT : T = ∑ s : Fin r, (w s : ℂ) • steeringOuterProd (ulaSteeringVec M (z s))) :
    ∃ (K : ℕ) (c : Fin K → ℝ) (z_pt : Fin K → Circle),
      K ≤ r ∧ Function.Injective z_pt ∧ (∀ i, 0 < c i) ∧
      T = ∑ i : Fin K, (c i : ℂ) • steeringOuterProd (ulaSteeringVec M (z_pt i)) := by
  classical
  let S_pos : Finset (Fin r) := Finset.univ.filter fun s ↦ 0 < w s
  let F : Finset Circle := S_pos.image z
  have hF_card : F.card ≤ r :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  let W : Circle → ℝ := fun ζ ↦ ∑ s ∈ S_pos.filter (fun s ↦ z s = ζ), w s
  have hW_pos : ∀ ζ ∈ F, 0 < W ζ := fun ζ hζ ↦ by
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hζ
    exact lt_of_lt_of_le (Finset.mem_filter.mp hs₀).2
      (Finset.single_le_sum (fun s _ ↦ hw s) (Finset.mem_filter.mpr ⟨hs₀, rfl⟩))
  have hsum_F : T = ∑ ζ ∈ F, (W ζ : ℂ) • steeringOuterProd (ulaSteeringVec M ζ) := by
    rw [hT, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin r ↦ 0 < w s)]
    have hzero : ∑ s ∈ Finset.univ.filter (fun s : Fin r ↦ ¬ 0 < w s),
        (w s : ℂ) • steeringOuterProd (ulaSteeringVec M (z s)) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        simp [le_antisymm (not_lt.mp (Finset.mem_filter.mp hs).2) (hw s)]
    rw [hzero, add_zero]; symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := z) (fun _ hs ↦ Finset.mem_image_of_mem z hs)]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    simp only [W, Complex.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun i ↦ W (e i).1, fun i ↦ (e i).1, hF_card,
    Subtype.val_injective.comp e.injective, fun i ↦ hW_pos _ (e i).2, ?_⟩
  rw [hsum_F, ← Finset.sum_coe_sort F, ← Equiv.sum_comp e]

private theorem exists_orthonormal_eigenbasis_of_isometry :
    ∀ (n : ℕ) {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W],
      Module.finrank ℂ W = n → ∀ (U : W →ₗ[ℂ] W), (∀ x y : W, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) →
      ∃ (u : Fin n → W) (z : Fin n → Circle),
        Orthonormal ℂ u ∧ (∀ s : Fin n, U (u s) = (z s : ℂ) • u s) ∧
        ∀ w : W, w = ∑ s : Fin n, ⟪u s, w⟫_ℂ • u s
  | 0, W, _, _, _, hn, _, _ => by
    have : Subsingleton W := Module.finrank_zero_iff.mp hn
    exact ⟨Fin.elim0, Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun i _ _ ↦ Fin.elim0 i⟩,
      fun i ↦ Fin.elim0 i, fun w ↦ Subsingleton.elim w _⟩
  | n + 1, W, _, _, _, hn, U, hU => by
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hn]; exact Nat.succ_pos n)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue U
    obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u₀ : W := ((‖v‖ : ℂ)⁻¹) • v
    have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ hv_norm_pos.ne']
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
    have hu₀_eig : U u₀ = μ • u₀ := by
      dsimp only [u₀]; rw [map_smul, Module.End.mem_eigenspace_iff.mp hv_eig, smul_comm]
    have hμ_norm : ‖μ‖ = 1 := by
      have h1 : ‖U u₀‖ ^ 2 = ‖u₀‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hU u₀ u₀]
      rw [hu₀_eig, norm_smul, hu₀_norm, mul_one, one_pow] at h1
      exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg μ])
    let z₀ : Circle := ⟨μ, mem_sphere_zero_iff_norm.mpr hμ_norm⟩
    have hμ_ne : starRingEnd ℂ μ ≠ 0 := by
      rw [← RCLike.star_def]
      exact star_ne_zero.mpr (norm_ne_zero_iff.mp (hμ_norm.trans_ne one_ne_zero))
    let K : Submodule ℂ W := ℂ ∙ u₀
    have hU_inv : ∀ w ∈ Kᗮ, U w ∈ Kᗮ := fun w hw ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢
      have h0 : starRingEnd ℂ μ * ⟪u₀, U w⟫_ℂ = 0 := by
        rw [← inner_smul_left, ← hu₀_eig, hU u₀ w, hw]
      exact (mul_eq_zero.mp h0).resolve_left hμ_ne
    have hK_orth_fin : Module.finrank ℂ Kᗮ = n := by
      have hadd := Submodule.finrank_add_finrank_orthogonal K
      have h1 : Module.finrank ℂ K = 1 := finrank_span_singleton hu₀_ne
      omega
    obtain ⟨u', z', horth', heig', hrepr'⟩ :=
      exists_orthonormal_eigenbasis_of_isometry n hK_orth_fin (U.restrict hU_inv)
        (fun x y ↦ hU x.1 y.1)
    let u : Fin (n + 1) → W := Fin.cases u₀ (fun s ↦ (u' s).1)
    let z : Fin (n + 1) → Circle := Fin.cases z₀ z'
    have horth : Orthonormal ℂ u := by
      refine ⟨fun i ↦ Fin.cases hu₀_norm (fun s ↦ horth'.1 s) i, fun i j hij ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨s, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨t, rfl⟩
      · exact (hij rfl).elim
      · dsimp only [u]; simp only [Fin.cases_zero, Fin.cases_succ]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (u' t).2
      · dsimp only [u]; simp only [Fin.cases_zero, Fin.cases_succ]
        rw [← inner_conj_symm,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (u' s).2, map_zero]
      · dsimp only [u]; simp only [Fin.cases_succ]
        exact horth'.2 fun h ↦ hij (congrArg Fin.succ h)
    have heig : ∀ i : Fin (n + 1), U (u i) = (z i : ℂ) • u i :=
      Fin.cases hu₀_eig fun s ↦ congrArg Subtype.val (heig' s)
    refine ⟨u, z, horth, heig, fun w ↦ ?_⟩
    have hu₀_in : ⟪u₀, u₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₀_norm]; norm_num
    let w_perp : W := w - ⟪u₀, w⟫_ℂ • u₀
    have hw_mem : w_perp ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        hu₀_in, mul_one, sub_self]
    have hw_exp := congrArg Kᗮ.subtype (hrepr' ⟨w_perp, hw_mem⟩)
    rw [map_sum] at hw_exp
    simp only [Submodule.coe_subtype, SetLike.val_smul] at hw_exp
    have hin_eq : ∀ s : Fin n, ⟪(u' s).1, w_perp⟫_ℂ = ⟪(u' s).1, w⟫_ℂ := fun s ↦ by
      have h0 : ⟪(u' s).1, u₀⟫_ℂ = 0 := by
        rw [← inner_conj_symm,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (u' s).2, map_zero]
      rw [inner_sub_right, inner_smul_right, h0, mul_zero, sub_zero]
    have hw_exp' : w_perp = ∑ s : Fin n, ⟪(u' s).1, w⟫_ℂ • (u' s).1 := by
      rw [hw_exp]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change ⟪(u' s).1, w_perp⟫_ℂ • (u' s).1 = _
      rw [hin_eq s]
    rw [Fin.sum_univ_succ]; dsimp only [u]
    simp only [Fin.cases_zero, Fin.cases_succ, ← hw_exp']
    dsimp only [w_perp]; rw [add_sub_cancel]

private theorem exists_ula_atomic_of_singular {M : ℕ} {T : Matrix (Fin M) (Fin M) ℂ}
    (hM : 1 ≤ M) (hT : T.PosSemidef) (hToep : T.IsToeplitz) (hsing : ¬ IsUnit T) :
    ∃ (K : ℕ) (c : Fin K → ℝ) (z_pt : Fin K → Circle),
      K ≤ M - 1 ∧ Function.Injective z_pt ∧ (∀ i, 0 < c i) ∧
      T = ∑ i : Fin K, (c i : ℂ) • steeringOuterProd (ulaSteeringVec M (z_pt i)) := by
  classical
  by_cases hT0 : T = 0
  · exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      by simp [hT0]⟩
  · let e := hT.isHermitian.eigenvectorBasis
    let lam := hT.isHermitian.eigenvalues
    let b : Fin M → EuclideanSpace ℂ (Fin M) := fun i ↦
      WithLp.toLp 2 fun k : Fin M ↦ (Real.sqrt (lam k) : ℂ) * (e k).ofLp i
    have hb_inner : ∀ i j : Fin M, ⟪b j, b i⟫_ℂ = T i j := fun i j ↦ by
      have hspec := congrArg (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X i j)
        hT.isHermitian.spectral_theorem
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Function.comp_apply, mul_ite, mul_zero, Matrix.IsHermitian.eigenvectorUnitary_apply,
        star_apply] at hspec
      rw [hspec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp only [Finset.mem_univ, ↓reduceIte, b, Pi.star_apply, star_mul', RCLike.star_def,
        Complex.conj_ofReal]
      have hsq : ((Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ)) = (lam k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hT.eigenvalues_nonneg k)]
      linear_combination (e k).ofLp i * starRingEnd ℂ ((e k).ofLp j) * hsq
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin M, lam k₀ = 0 := by
      by_contra hall; push Not at hall
      exact hsing ((hT.isHermitian.posDef_iff_eigenvalues_pos.mpr fun k ↦
        lt_of_le_of_ne (hT.eigenvalues_nonneg k) (Ne.symm (hall k))).isUnit)
    let proj_k₀ : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] ℂ :=
      { toFun := fun v ↦ v.ofLp k₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let H₀ : Submodule ℂ (EuclideanSpace ℂ (Fin M)) := LinearMap.ker proj_k₀
    have hb_H₀ : ∀ i : Fin M, b i ∈ H₀ := fun i ↦ by change (b i).ofLp k₀ = 0; simp [b, hk₀]
    have hfin_H₀ : Module.finrank ℂ H₀ = M - 1 := by
      have hsurj : LinearMap.range proj_k₀ = ⊤ := eq_top_iff.mpr fun c _ ↦
        ⟨EuclideanSpace.single k₀ c, by change (EuclideanSpace.single k₀ c).ofLp k₀ = c; simp⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker proj_k₀
      rw [hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrn
      change 1 + Module.finrank ℂ H₀ = M at hrn
      omega
    have hb0_ne : b ⟨0, hM⟩ ≠ 0 := fun hb0 ↦ by
      have hdiag0 : T ⟨0, hM⟩ ⟨0, hM⟩ = 0 := by rw [← hb_inner, hb0, inner_zero_left]
      have hbnorm0 : ∀ m : Fin M, b m = 0 := fun m ↦ by
        have hm := hToep m m ⟨0, hM⟩ ⟨0, hM⟩ (by omega)
        rwa [hdiag0, ← hb_inner, inner_self_eq_zero] at hm
      exact hT0 (Matrix.ext fun i j ↦ by simp [← hb_inner i j, hbnorm0 j])
    let P : ℕ → Prop := fun n ↦ ∃ hn : n ≤ M,
      LinearIndependent ℂ (fun s : Fin n ↦ b ⟨s.1, s.2.trans_le hn⟩)
    have hP1 : P 1 := ⟨hM, linearIndependent_unique_iff.mpr hb0_ne⟩
    have hnotPM : ¬ P M := by
      rintro ⟨_, hli⟩
      have hli_H₀ : LinearIndependent ℂ (fun i : Fin M ↦ (⟨b i, hb_H₀ i⟩ : H₀)) :=
        LinearIndependent.of_comp H₀.subtype hli
      have hle := hli_H₀.fintype_card_le_finrank
      rw [Fintype.card_fin, hfin_H₀] at hle; omega
    let Q_dep : ℕ → Prop := fun n ↦ ¬ P (n + 1)
    have hQM1 : Q_dep (M - 1) := by dsimp only [Q_dep]; rwa [Nat.sub_add_cancel hM]
    have hex_Q : ∃ n, Q_dep n := ⟨M - 1, hQM1⟩
    let r := Nat.find hex_Q
    have hr_not : ¬ P (r + 1) := Nat.find_spec hex_Q
    have hr_pos : 1 ≤ r := by
      by_contra hlt; have hr0 : r = 0 := by omega
      exact hr_not (hr0 ▸ hP1)
    have hr_lt_M : r < M := Nat.lt_of_le_of_lt (Nat.find_min' hex_Q hQM1) (by omega)
    have hPr : P r := by
      have hprev := Nat.find_min hex_Q (show r - 1 < r by omega)
      dsimp only [Q_dep] at hprev; rwa [Nat.sub_add_cancel hr_pos, not_not] at hprev
    obtain ⟨_, hli_r⟩ := hPr
    let gen : Fin r → EuclideanSpace ℂ (Fin M) := fun s ↦ b ⟨s.1, s.2.trans hr_lt_M⟩
    let V : Submodule ℂ (EuclideanSpace ℂ (Fin M)) := Submodule.span ℂ (Set.range gen)
    have hbr_mem : b ⟨r, hr_lt_M⟩ ∈ V := by
      by_contra hnot_mem
      have hli_succ : LinearIndependent ℂ
          (fun s : Fin (r + 1) ↦ b ⟨s.1, s.2.trans_le hr_lt_M⟩) :=
        linearIndependent_finSucc'.mpr ⟨hli_r, hnot_mem⟩
      exact hr_not ⟨hr_lt_M, hli_succ⟩
    let e_V : Module.Basis (Fin r) ℂ V := Module.Basis.span hli_r
    have he_V_val : ∀ s : Fin r, (e_V s : EuclideanSpace ℂ (Fin M)) = gen s :=
      fun s ↦ congrArg Subtype.val (Module.Basis.span_apply hli_r s)
    have hfin_V : Module.finrank ℂ V = r := by
      rw [Module.finrank_eq_card_basis e_V, Fintype.card_fin]
    have hsucc_lt : ∀ s : Fin r, s.1 + 1 < M := fun s ↦ by have := s.2; omega
    have hsucc_mem : ∀ s : Fin r, b ⟨s.1 + 1, hsucc_lt s⟩ ∈ V := fun s ↦ by
      by_cases hs : s.1 + 1 < r
      · exact Submodule.subset_span ⟨⟨s.1 + 1, hs⟩, rfl⟩
      · have hsr : s.1 + 1 = r := by have := s.2; omega
        simpa [hsr] using hbr_mem
    let shift_gen : Fin r → V := fun s ↦ ⟨b ⟨s.1 + 1, hsucc_lt s⟩, hsucc_mem s⟩
    let U : V →ₗ[ℂ] V := e_V.constr ℂ shift_gen
    have hU_basis : ∀ s : Fin r, U (e_V s) = shift_gen s := fun s ↦ e_V.constr_basis ℂ shift_gen s
    have hU_isom : ∀ x y : V, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y ↦ by
      rw [← e_V.sum_repr x, ← e_V.sum_repr y, map_sum, map_sum]
      simp only [map_smul, sum_inner, inner_smul_left]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [inner_sum, inner_smul_right]; congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      congr 1; rw [hU_basis s, hU_basis t]
      change ⟪b ⟨s.1 + 1, _⟩, b ⟨t.1 + 1, _⟩⟫_ℂ =
        ⟪(e_V s : EuclideanSpace ℂ (Fin M)), (e_V t : EuclideanSpace ℂ (Fin M))⟫_ℂ
      rw [he_V_val s, he_V_val t, hb_inner, hb_inner]; exact hToep _ _ _ _ (by simp)
    let v₀ : V := e_V ⟨0, hr_pos⟩
    have hv₀_val : (v₀ : EuclideanSpace ℂ (Fin M)) = b ⟨0, hM⟩ := he_V_val ⟨0, hr_pos⟩
    have hpow_isom : ∀ (n : ℕ) (x y : V), ⟪U^[n] x, U^[n] y⟫_ℂ = ⟪x, y⟫_ℂ := fun n ↦ by
      induction n with
      | zero => intro x y; rfl
      | succ n ih =>
        intro x y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hU_isom, ih]
    have hb_pow : ∀ (m : ℕ) (hm : m < M),
        b ⟨m, hm⟩ = ((U^[m] v₀ : V) : EuclideanSpace ℂ (Fin M)) := fun m ↦ by
      induction m with
      | zero => intro hm; simpa using hv₀_val.symm
      | succ m ih =>
        intro hm1
        have hm : m < M := Nat.lt_of_succ_lt hm1
        let wm : V := U^[m] v₀; let wm1 : V := U^[m + 1] v₀
        have hwm1_eq : wm1 = U wm := Function.iterate_succ_apply' U m v₀
        have hin_shift : ∀ s : Fin r,
            ⟪(U (e_V s) : EuclideanSpace ℂ (Fin M)), b ⟨m + 1, hm1⟩⟫_ℂ =
              ⟪(U (e_V s) : EuclideanSpace ℂ (Fin M)), (wm1 : EuclideanSpace ℂ (Fin M))⟫_ℂ :=
          fun s ↦ by
            rw [hwm1_eq]
            have h1 : ⟪(U (e_V s) : EuclideanSpace ℂ (Fin M)), b ⟨m + 1, hm1⟩⟫_ℂ =
                ⟪(e_V s : EuclideanSpace ℂ (Fin M)), b ⟨m, hm⟩⟫_ℂ := by
              rw [hU_basis s, he_V_val s]
              change ⟪b ⟨s.1 + 1, _⟩, b ⟨m + 1, hm1⟩⟫_ℂ = ⟪b ⟨s.1, _⟩, b ⟨m, hm⟩⟫_ℂ
              rw [hb_inner, hb_inner]; exact hToep _ _ _ _ (by simp)
            rw [h1, ih hm]; exact (hU_isom (e_V s) wm).symm
        have hin_wm1 : ⟪(wm1 : EuclideanSpace ℂ (Fin M)), b ⟨m + 1, hm1⟩⟫_ℂ =
            ⟪(wm1 : EuclideanSpace ℂ (Fin M)), (wm1 : EuclideanSpace ℂ (Fin M))⟫_ℂ := by
          have hexp : (wm1 : EuclideanSpace ℂ (Fin M)) =
              ∑ s : Fin r, (e_V.repr wm s) • (U (e_V s) : EuclideanSpace ℂ (Fin M)) := by
            have hsub := congrArg V.subtype
              (show wm1 = ∑ s : Fin r, (e_V.repr wm s) • U (e_V s) by
                rw [hwm1_eq, ← e_V.sum_repr wm, map_sum]; simp [map_smul])
            rwa [map_sum] at hsub
          have h1 : ⟪(wm1 : EuclideanSpace ℂ (Fin M)), b ⟨m + 1, hm1⟩⟫_ℂ =
              ∑ s : Fin r, starRingEnd ℂ (e_V.repr wm s) *
                ⟪(U (e_V s) : EuclideanSpace ℂ (Fin M)), b ⟨m + 1, hm1⟩⟫_ℂ := by
            rw [hexp, sum_inner]; simp only [inner_smul_left]
          have h2 : ⟪(wm1 : EuclideanSpace ℂ (Fin M)), (wm1 : EuclideanSpace ℂ (Fin M))⟫_ℂ =
              ∑ s : Fin r, starRingEnd ℂ (e_V.repr wm s) *
                ⟪(U (e_V s) : EuclideanSpace ℂ (Fin M)), (wm1 : EuclideanSpace ℂ (Fin M))⟫_ℂ := by
            nth_rw 1 [hexp]; rw [sum_inner]; simp only [inner_smul_left]
          rw [h1, h2]; exact Finset.sum_congr rfl fun s _ ↦ congrArg _ (hin_shift s)
        have hnorm_eq : ⟪b ⟨m + 1, hm1⟩, b ⟨m + 1, hm1⟩⟫_ℂ =
            ⟪(wm1 : EuclideanSpace ℂ (Fin M)), (wm1 : EuclideanSpace ℂ (Fin M))⟫_ℂ := by
          change ⟪b ⟨m + 1, hm1⟩, b ⟨m + 1, hm1⟩⟫_ℂ = ⟪wm1, wm1⟫_ℂ
          rw [hpow_isom (m + 1) v₀ v₀]
          change ⟪b ⟨m + 1, hm1⟩, b ⟨m + 1, hm1⟩⟫_ℂ =
            ⟪(v₀ : EuclideanSpace ℂ (Fin M)), (v₀ : EuclideanSpace ℂ (Fin M))⟫_ℂ
          rw [hv₀_val, hb_inner, hb_inner]; exact hToep _ _ _ _ (by simp)
        have hdiff0 : ⟪b ⟨m + 1, hm1⟩ - (wm1 : EuclideanSpace ℂ (Fin M)),
            b ⟨m + 1, hm1⟩ - (wm1 : EuclideanSpace ℂ (Fin M))⟫_ℂ = 0 := by
          have hconj : ⟪b ⟨m + 1, hm1⟩, (wm1 : EuclideanSpace ℂ (Fin M))⟫_ℂ =
              ⟪(wm1 : EuclideanSpace ℂ (Fin M)), (wm1 : EuclideanSpace ℂ (Fin M))⟫_ℂ := by
            rw [← inner_conj_symm, hin_wm1, inner_conj_symm]
          rw [inner_sub_left, inner_sub_right, inner_sub_right, hnorm_eq, hin_wm1, hconj]; ring
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff0)
    obtain ⟨u, z, horth, heig, hrepr⟩ :=
      exists_orthonormal_eigenbasis_of_isometry r hfin_V U hU_isom
    have hv_pow : ∀ m : ℕ, U^[m] v₀ = ∑ s : Fin r, (⟪u s, v₀⟫_ℂ * (z s : ℂ) ^ m) • u s := fun m ↦ by
      induction m with
      | zero => simpa using hrepr v₀
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_smul, heig s, smul_smul, pow_succ, mul_assoc]
    let w_raw : Fin r → ℝ := fun s ↦ ‖⟪u s, v₀⟫_ℂ‖ ^ 2
    have hT_raw : T = ∑ s : Fin r, (w_raw s : ℂ) • steeringOuterProd (ulaSteeringVec M (z s)) := by
      ext i j; rw [← hb_inner i j, hb_pow i.1 i.2, hb_pow j.1 j.2]
      change ⟪U^[j.1] v₀, U^[i.1] v₀⟫_ℂ = _
      rw [hv_pow j.1, hv_pow i.1, sum_inner]
      simp only [Matrix.sum_apply, Matrix.smul_apply, steeringOuterProd_apply, ulaSteeringVec_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single s]
      · have hus : ⟪u s, u s⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 s]; norm_num
        rw [inner_smul_left, inner_smul_right, hus, mul_one]
        simp only [w_raw, RCLike.star_def, map_mul, ← Complex.conj_mul', Complex.ofReal_pow]; ring
      · intro t _ hts
        rw [inner_smul_left, inner_smul_right, horth.2 hts.symm, mul_zero, mul_zero]
      · intro hs; exact (hs (Finset.mem_univ s)).elim
    obtain ⟨K, c, z_pt, hK_le, hinj, hc_pos, hT_eq⟩ :=
      exists_dedup_ula_atoms w_raw z (fun _ ↦ sq_nonneg _) hT_raw
    exact ⟨K, c, z_pt, hK_le.trans (by omega), hinj, hc_pos, hT_eq⟩

/-- **Carathéodory–Toeplitz Vandermonde decomposition**: every $M \times M$ positive semidefinite
Toeplitz matrix $T \in \mathbb{C}^{M \times M}$ admits a representation
$T = \sum_{i=1}^K c_i\, a_{\mathrm{ULA}}(z_i) a_{\mathrm{ULA}}(z_i)^H$ with $K \le M$ distinct
points $z_i \in \mathbb{T}$ (`Circle`) and strictly positive weights $c_i > 0$. -/
theorem exists_ula_atomic_eq_of_posSemidef_isToeplitz {M : ℕ} {T : Matrix (Fin M) (Fin M) ℂ}
    (hT : T.PosSemidef) (hToep : T.IsToeplitz) :
    ∃ (K : ℕ) (c : Fin K → ℝ) (z_pt : Fin K → Circle),
      K ≤ M ∧ Function.Injective z_pt ∧ (∀ i, 0 < c i) ∧
      T = ∑ i : Fin K, (c i : ℂ) • steeringOuterProd (ulaSteeringVec M (z_pt i)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨0, Fin.elim0, Fin.elim0, le_rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      Matrix.ext fun i ↦ Fin.elim0 i⟩
  · by_cases hunit : IsUnit T
    · have hpd : T.PosDef := hT.isHermitian.posDef_iff_eigenvalues_pos.mpr fun k ↦ by
        have hdet : T.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det T).mp hunit).ne_zero
        rw [hT.isHermitian.det_eq_prod_eigenvalues] at hdet
        exact lt_of_le_of_ne (hT.eigenvalues_nonneg k) (Ne.symm (Complex.ofReal_ne_zero.mp
          fun h0 ↦ hdet (Finset.prod_eq_zero (Finset.mem_univ k) h0)))
      let u₀ : Fin M → ℂ := ulaSteeringVec M (1 : Circle)
      have hu₀_ne : u₀ ≠ 0 :=
        fun h0 ↦ one_ne_zero (α := ℂ) (by simpa [u₀] using congrFun h0 ⟨0, hM⟩)
      let β : ℝ := (star u₀ ⬝ᵥ (T⁻¹ *ᵥ u₀)).re
      have hβ_pos : 0 < β := hpd.inv.re_dotProduct_pos hu₀_ne
      let α : ℝ := β⁻¹; have hα_pos : 0 < α := inv_pos.mpr hβ_pos
      let T₁ : Matrix (Fin M) (Fin M) ℂ := T - (α : ℂ) • steeringOuterProd u₀
      have hT₁_toep : T₁.IsToeplitz := by
        rw [show T₁ = T + (-(α : ℂ)) • steeringOuterProd u₀ by simp [T₁, sub_eq_add_neg]]
        exact hToep.add ((isToeplitz_steeringOuterProd_ulaSteeringVec M 1).smul _)
      have hT_inv_v : ∀ d : Fin M → ℂ, T *ᵥ (T⁻¹ *ᵥ d) = d := fun d ↦ by
        rw [mulVec_mulVec, mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hpd.isUnit),
          one_mulVec]
      have hquad_re : ∀ {A : Matrix (Fin M) (Fin M) ℂ}, A.IsHermitian → ∀ y : Fin M → ℂ,
          star y ⬝ᵥ (A *ᵥ y) = ((star y ⬝ᵥ (A *ᵥ y)).re : ℂ) := fun {A} hA y ↦ by
        have hc : star (star y ⬝ᵥ (A *ᵥ y)) = star y ⬝ᵥ (A *ᵥ y) := by
          rw [dotProduct_mulVec]; nth_rw 1 [← hA.eq]
          rw [← star_mulVec, star_dotProduct, star_star, dotProduct_mulVec]
        exact (Complex.conj_eq_iff_re.mp hc).symm
      have hβ_complex : star u₀ ⬝ᵥ (T⁻¹ *ᵥ u₀) = (β : ℂ) := hquad_re hpd.inv.isHermitian u₀
      have hT₁_psd : T₁.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hpd.isHermitian.sub (by
          rw [IsHermitian, conjTranspose_smul, (isHermitian_steeringOuterProd u₀).eq,
            RCLike.star_def, Complex.conj_ofReal]), fun x ↦ ?_⟩
        let v := T⁻¹ *ᵥ u₀; let z : ℂ := star u₀ ⬝ᵥ x
        have hTv : T *ᵥ v = u₀ := hT_inv_v u₀
        have hxv : star x ⬝ᵥ (T *ᵥ v) = star z := by rw [hTv]; simp [z, dotProduct, mul_comm]
        have hvx : star v ⬝ᵥ (T *ᵥ x) = z := by
          have hc : star (star v ⬝ᵥ (T *ᵥ x)) = star x ⬝ᵥ (T *ᵥ v) := by
            rw [dotProduct_mulVec]; nth_rw 1 [← hpd.isHermitian.eq]
            rw [← star_mulVec, star_dotProduct, star_star, dotProduct_mulVec]
          rw [hxv] at hc; exact star_injective hc
        have hvv : star v ⬝ᵥ (T *ᵥ v) = (β : ℂ) := by
          rw [hTv, show star v ⬝ᵥ u₀ = star (star u₀ ⬝ᵥ v) by simp [dotProduct, mul_comm],
            hβ_complex, RCLike.star_def, Complex.conj_ofReal]
        have hnn : 0 ≤ (star ((β : ℂ) • x - z • v) ⬝ᵥ (T *ᵥ ((β : ℂ) • x - z • v))).re :=
          (RCLike.nonneg_iff.mp (hpd.posSemidef.dotProduct_mulVec_nonneg ((β : ℂ) • x - z • v))).1
        have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hstarβ : star (β : ℂ) = (β : ℂ) := Complex.conj_ofReal β
        have hexp : star ((β : ℂ) • x - z • v) ⬝ᵥ (T *ᵥ ((β : ℂ) • x - z • v)) =
            ((β : ℂ) ^ 2) * (star x ⬝ᵥ (T *ᵥ x)) - (β : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          simp only [star_sub, star_smul, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
            dotProduct_smul, smul_dotProduct, smul_eq_mul, hvx, hxv, hvv, hstarβ]
          linear_combination -(β : ℂ) * hzz
        have hTx_eq := hquad_re hpd.isHermitian x
        rw [hexp, hTx_eq, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_sub, Complex.ofReal_re] at hnn
        have hcs : α * ‖z‖ ^ 2 ≤ (star x ⬝ᵥ (T *ᵥ x)).re := by
          dsimp only [α]; rw [inv_mul_le_iff₀ hβ_pos]; nlinarith
        rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, quadForm_steeringOuterProd,
          hTx_eq, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
        exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hcs)
      have hT₁_sing : ¬ IsUnit T₁ := fun hunit₁ ↦ by
        let v := T⁻¹ *ᵥ u₀
        have hv_ne : v ≠ 0 := fun hv0 ↦ hu₀_ne (by simpa [v, hv0] using (hT_inv_v u₀).symm)
        have hout : steeringOuterProd u₀ *ᵥ v = (β : ℂ) • u₀ := by
          ext m
          calc (steeringOuterProd u₀ *ᵥ v) m = u₀ m * (star u₀ ⬝ᵥ v) := by
                simp only [mulVec, dotProduct, steeringOuterProd_apply, Pi.star_apply,
                  Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = ((β : ℂ) • u₀) m := by rw [hβ_complex, Pi.smul_apply, smul_eq_mul, mul_comm]
        have hmul0 : T₁ *ᵥ v = 0 := by
          rw [sub_mulVec, hT_inv_v u₀, smul_mulVec, hout, smul_smul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hβ_pos.ne', Complex.ofReal_one, one_smul, sub_self]
        have hdet₁ := (Matrix.isUnit_iff_isUnit_det T₁).mp hunit₁
        exact hv_ne (by
          rw [← one_mulVec v, ← nonsing_inv_mul T₁ hdet₁, ← mulVec_mulVec, hmul0, mulVec_zero])
      obtain ⟨K₁, c₁, z₁, hK₁, _, hc₁_pos, hT₁_eq⟩ :=
        exists_ula_atomic_of_singular hM hT₁_psd hT₁_toep hT₁_sing
      let w_ext : Fin (K₁ + 1) → ℝ := Fin.cases α c₁
      let z_ext : Fin (K₁ + 1) → Circle := Fin.cases 1 z₁
      have hT_ext : T = ∑ s : Fin (K₁ + 1),
          (w_ext s : ℂ) • steeringOuterProd (ulaSteeringVec M (z_ext s)) := by
        rw [Fin.sum_univ_succ]; dsimp only [w_ext, z_ext]
        simp only [Fin.cases_zero, Fin.cases_succ, ← hT₁_eq, T₁, add_sub_cancel, u₀]
      obtain ⟨K, c, z_pt, hK_le, hinj, hc_pos, hT_eq⟩ :=
        exists_dedup_ula_atoms w_ext z_ext (Fin.cases hα_pos.le fun s ↦ (hc₁_pos s).le) hT_ext
      exact ⟨K, c, z_pt, hK_le.trans (by omega), hinj, hc_pos, hT_eq⟩
    · obtain ⟨K, c, z_pt, hK_le, hinj, hc_pos, hT_eq⟩ :=
        exists_ula_atomic_of_singular hM hT hToep hunit
      exact ⟨K, c, z_pt, hK_le.trans (Nat.sub_le M 1), hinj, hc_pos, hT_eq⟩

private theorem restrict_finset_eq_sum_dirac {Q : Type*} [MeasurableSpace Q]
    [MeasurableSingletonClass Q] (μ : Measure Q) (F : Finset Q)
    [IsFiniteMeasure (μ.restrict (F : Set Q))] :
    μ.restrict (F : Set Q) =
      ∑ q ∈ F.filter (fun q ↦ 0 < μ.real {q}), ENNReal.ofReal (μ.real {q}) • Measure.dirac q := by
  classical
  have hfin_pt : ∀ q ∈ F, μ {q} ≠ ⊤ :=
    fun q hq ↦ ne_top_of_le_ne_top (measure_ne_top (μ.restrict (F : Set Q)) univ)
      (by rw [Measure.restrict_apply_univ]; exact measure_mono (singleton_subset_iff.mpr hq))
  have haux : ∀ S : Finset Q, (∀ q ∈ S, μ {q} ≠ ⊤) → μ.restrict (S : Set Q) =
      ∑ q ∈ S.filter (fun q ↦ 0 < μ.real {q}), ENNReal.ofReal (μ.real {q}) • Measure.dirac q := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert q₀ S' hq₀ ih =>
      intro hS_fin
      have hq₀_fin : μ {q₀} ≠ ⊤ := hS_fin q₀ (Finset.mem_insert_self q₀ S')
      have ih' := ih fun q hq ↦ hS_fin q (Finset.mem_insert_of_mem hq)
      have hdisj : Disjoint ({q₀} : Set Q) (S' : Set Q) := by simp [hq₀]
      have hsing : μ.restrict ({q₀} : Set Q) = μ {q₀} • Measure.dirac q₀ := by
        ext E hE
        rw [Measure.restrict_apply hE, smul_apply, Measure.dirac_apply' q₀ hE, smul_eq_mul]
        by_cases hmem : q₀ ∈ E
        · rw [inter_eq_self_of_subset_right (singleton_subset_iff.mpr hmem)]; simp [hmem]
        · rw [(disjoint_singleton_right.mpr hmem).inter_eq]; simp [hmem]
      rw [Finset.coe_insert, ← singleton_union, Measure.restrict_union hdisj S'.measurableSet,
        hsing, ih', Finset.filter_insert]
      split_ifs with hpos
      · rw [Finset.sum_insert (fun hm ↦ hq₀ (Finset.mem_filter.mp hm).1), Measure.real_def,
          ENNReal.ofReal_toReal hq₀_fin]
      · have h0 : μ.real {q₀} = 0 := le_antisymm (not_lt.mp hpos) measureReal_nonneg
        simp [(measureReal_eq_zero_iff hq₀_fin).mp h0]
  exact haux F hfin_pt

private theorem finite_and_card_ula_activeLeakageSet_le {d : ℕ} {τ : ℝ}
    {w : Fin (d + 1) → ℂ} (hfeas : ∀ z : Circle, ‖star (ulaSteeringVec (d + 1) z) ⬝ᵥ w‖ ^ 2 ≤ τ)
    {z₀ : Circle} (hz₀ : ‖star (ulaSteeringVec (d + 1) z₀) ⬝ᵥ w‖ ^ 2 < τ) :
    ∃ F : Finset Circle, activeLeakageSet (ulaSteeringVec (d + 1)) univ τ w = (F : Set Circle) ∧
      F.card ≤ d := by
  classical
  let P₁ : ℂ[X] := ∑ m : Fin (d + 1), C (w m) * X ^ (d - m.1)
  let P₂ : ℂ[X] := ∑ m : Fin (d + 1), C (star (w m)) * X ^ m.1
  let Q : ℂ[X] := C (τ : ℂ) * X ^ d - P₁ * P₂
  have hdeg₁ : P₁.natDegree ≤ d := (natDegree_sum_le _ _).trans (Finset.sup_le fun m _ ↦
    (natDegree_C_mul_X_pow_le (w m) (d - m.1)).trans (Nat.sub_le d m.1))
  have hdeg₂ : P₂.natDegree ≤ d := (natDegree_sum_le _ _).trans (Finset.sup_le fun m _ ↦
    (natDegree_C_mul_X_pow_le (star (w m)) m.1).trans (Nat.lt_succ_iff.mp m.2))
  have hdegQ : Q.natDegree ≤ 2 * d := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_X_pow_le (τ : ℂ) d).trans (by omega))
    ((natDegree_mul_le (p := P₁) (q := P₂)).trans (by omega)))
  have heval_Q : ∀ z : Circle, Q.eval (z : ℂ) =
      (z : ℂ) ^ d * (((τ - ‖star (ulaSteeringVec (d + 1) z) ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ)) := fun z ↦ by
    have hP₁ : P₁.eval (z : ℂ) = (z : ℂ) ^ d * (star (ulaSteeringVec (d + 1) z) ⬝ᵥ w) := by
      rw [← coe_evalRingHom, map_sum, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, Pi.star_apply,
        ulaSteeringVec_apply, star_pow, RCLike.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
      have hpow : (z : ℂ) ^ (d - m.1) * (z : ℂ) ^ m.1 = (z : ℂ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp m.2)]
      have hnz : (z : ℂ) ^ m.1 ≠ 0 := pow_ne_zero _ z.coe_ne_zero
      rw [inv_pow, ← hpow, mul_assoc, mul_inv_cancel_left₀ hnz, mul_comm]
    have hP₂ : P₂.eval (z : ℂ) = star (star (ulaSteeringVec (d + 1) z) ⬝ᵥ w) := by
      rw [← coe_evalRingHom, map_sum, dotProduct, star_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, Pi.star_apply,
        ulaSteeringVec_apply, star_mul', star_star]
      exact mul_comm _ _
    have hnorm : (star (ulaSteeringVec (d + 1) z) ⬝ᵥ w) *
        star (star (ulaSteeringVec (d + 1) z) ⬝ᵥ w) =
        ((‖star (ulaSteeringVec (d + 1) z) ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_mul, hP₁, hP₂, mul_assoc, hnorm,
      Complex.ofReal_sub]; ring
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have hev := heval_Q z₀; rw [h0, eval_zero] at hev
    exact (mul_ne_zero (pow_ne_zero d z₀.coe_ne_zero)
      (Complex.ofReal_ne_zero.mpr (by linarith))) hev.symm
  have hmult : ∀ z ∈ activeLeakageSet (ulaSteeringVec (d + 1)) univ τ w,
      2 ≤ Q.rootMultiplicity (z : ℂ) := fun z hz ↦ by
    have hz_act := (mem_activeLeakageSet_iff.mp hz).2
    have hroot : Q.IsRoot (z : ℂ) := by
      rw [IsRoot.def, heval_Q z, hz_act, sub_self, Complex.ofReal_zero, mul_zero]
    let g : ℝ → ℝ := fun θ ↦ τ - ‖star (ulaSteeringVec (d + 1) (Circle.exp θ)) ⬝ᵥ w‖ ^ 2
    have hg_nn : ∀ θ : ℝ, 0 ≤ g θ := fun θ ↦ sub_nonneg.mpr (hfeas (Circle.exp θ))
    let θ₀ : ℝ := (z : ℂ).arg
    have hexp₀ : Circle.exp θ₀ = z := Circle.exp_arg z
    let E₁ : ℝ → ℂ := fun θ ↦ Complex.exp (-((d : ℕ) : ℂ) * ((θ : ℂ) * Complex.I))
    let E₂ : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
    have hE₂₀ : E₂ θ₀ = (z : ℂ) := (Circle.coe_exp θ₀).symm.trans (congrArg Subtype.val hexp₀)
    have hH_eq : ∀ θ : ℝ, E₁ θ * Q.eval (E₂ θ) = (g θ : ℂ) := fun θ ↦ by
      change E₁ θ * Q.eval (Circle.exp θ : ℂ) = (g θ : ℂ)
      rw [heval_Q (Circle.exp θ), ← mul_assoc]
      have h1 : E₁ θ * (Circle.exp θ : ℂ) ^ d = 1 := by
        rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
        have h0 : -((d : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) + (d : ℂ) * ((θ : ℂ) * Complex.I) = 0 :=
          by ring
        rw [h0, Complex.exp_zero]
      rw [h1, one_mul]
    have hd_E₂ : HasDerivAt E₂ (E₂ θ₀ * Complex.I) θ₀ :=
      (Complex.hasDerivAt_exp _).comp θ₀
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ₀)).mul_const Complex.I)
    let W₀ : ℂ := Q.derivative.eval (z : ℂ) * ((z : ℂ) * Complex.I)
    have hd_Q : HasDerivAt (fun θ : ℝ ↦ Q.eval (E₂ θ)) W₀ θ₀ := by
      dsimp only [W₀]; rw [← hE₂₀]; exact (Q.hasDerivAt (E₂ θ₀)).comp θ₀ hd_E₂
    have hslope_Q : Tendsto (fun t : ℝ ↦ t⁻¹ • Q.eval (E₂ (θ₀ + t))) (𝓝[≠] 0) (𝓝 W₀) := by
      have hQ0 : Q.eval (E₂ θ₀) = 0 := by rw [hE₂₀]; exact hroot
      simpa [hQ0] using hasDerivAt_iff_tendsto_slope_zero.mp hd_Q
    have hE₁_tend : Tendsto (fun t : ℝ ↦ E₁ (θ₀ + t)) (𝓝[≠] 0) (𝓝 (E₁ θ₀)) := by
      have hc : Continuous (fun t : ℝ ↦ E₁ (θ₀ + t)) := by dsimp only [E₁]; fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    let D₀ : ℂ := E₁ θ₀ * W₀
    have hlim_D₀ : Tendsto (fun t : ℝ ↦ ((t⁻¹ * g (θ₀ + t) : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 D₀) := by
      refine (hE₁_tend.mul hslope_Q).congr fun t ↦ ?_
      rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
      linear_combination (t : ℂ)⁻¹ * hH_eq (θ₀ + t)
    have hlim_re : Tendsto (fun t : ℝ ↦ t⁻¹ * g (θ₀ + t)) (𝓝[≠] 0) (𝓝 D₀.re) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto D₀).comp hlim_D₀
    have hlim_im : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[≠] 0) (𝓝 D₀.im) := by
      simpa [Function.comp_def] using (Complex.continuous_im.tendsto D₀).comp hlim_D₀
    have hpos_sub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ ht ↦ ne_of_gt ht
    have hneg_sub : Iio (0 : ℝ) ⊆ {0}ᶜ := fun _ ht ↦ ne_of_lt ht
    have hre_ge : 0 ≤ D₀.re := ge_of_tendsto (hlim_re.mono_left (nhdsWithin_mono 0 hpos_sub))
      (eventually_nhdsWithin_of_forall (s := Ioi (0 : ℝ)) fun t ht ↦
        mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (hg_nn (θ₀ + t)))
    have hre_le : D₀.re ≤ 0 := le_of_tendsto (hlim_re.mono_left (nhdsWithin_mono 0 hneg_sub))
      (eventually_nhdsWithin_of_forall (s := Iio (0 : ℝ)) fun t ht ↦
        mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (le_of_lt ht)) (hg_nn (θ₀ + t)))
    have him0 : D₀.im = 0 := tendsto_nhds_unique
      (hlim_im.mono_left (nhdsWithin_mono 0 hpos_sub)) tendsto_const_nhds
    have hD0 : D₀ = 0 := Complex.ext (le_antisymm hre_le hre_ge) him0
    have hderiv_root : Q.derivative.IsRoot (z : ℂ) := by
      rw [IsRoot.def]
      have hm := (mul_eq_zero.mp hD0).resolve_left (Complex.exp_ne_zero _)
      exact (mul_eq_zero.mp hm).resolve_right (mul_ne_zero z.coe_ne_zero Complex.I_ne_zero)
    have hQ'_ne : Q.derivative ≠ 0 := fun h0 ↦ by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp h0)] at hroot hQ_ne
      rw [IsRoot.def, eval_C] at hroot; exact hQ_ne (by simp [hroot])
    have hpos_d := (Polynomial.rootMultiplicity_pos hQ'_ne).mpr hderiv_root
    rw [Polynomial.derivative_rootMultiplicity_of_root hroot] at hpos_d; omega
  let S_act := activeLeakageSet (ulaSteeringVec (d + 1)) univ τ w
  have hsub_roots : ((↑) : Circle → ℂ) '' S_act ⊆ (Q.roots.toFinset : Set ℂ) := by
    rintro _ ⟨z, hz, rfl⟩; rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ_ne]
    exact (Polynomial.rootMultiplicity_pos hQ_ne).mp (lt_of_lt_of_le zero_lt_two (hmult z hz))
  have hfin_S : S_act.Finite :=
    (Q.roots.toFinset.finite_toSet.subset hsub_roots).of_finite_image Circle.coe_injective.injOn
  let F : Finset Circle := hfin_S.toFinset
  let F_C : Finset ℂ := F.image ((↑) : Circle → ℂ)
  have hcard_FC : F_C.card = F.card :=
    Finset.card_image_of_injOn fun _ _ _ _ h ↦ Circle.coe_injective h
  have h2_le : 2 * F.card ≤ 2 * d := by
    calc 2 * F.card = 2 * F_C.card := by rw [hcard_FC]
      _ = ∑ _ ∈ F_C, 2 := by simp [mul_comm]
      _ ≤ ∑ ζ ∈ F_C, Q.rootMultiplicity ζ := Finset.sum_le_sum fun ζ hζ ↦ by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hζ
          exact hmult z (hfin_S.mem_toFinset.mp hz)
      _ ≤ Q.natDegree := Polynomial.sum_rootMultiplicity_le_natDegree Q F_C
      _ ≤ 2 * d := hdegQ
  exact ⟨F, hfin_S.coe_toFinset.symm, by omega⟩

/-- **ULA Carathéodory–Toeplitz Sparsity Theorem**: on the full spatial-frequency circle
$\mathcal{G} = \mathbb{T}$ (`Set.univ : Set Circle`) with `ulaSteeringVec M`, under Slater's
condition there exists a primal optimum $w^\star$ and a purely atomic dual optimum
$\mu^\star = \sum_{i=1}^K c_i \delta_{z_i^\star}$ with at most $K \le M$ distinct active-set atoms
and zero duality gap. -/
theorem exists_ula_sparse_atomic_dual_optimal {M : ℕ} (a_t : Fin M → ℂ) {τ P_tot : ℝ}
    (hslater : HasSlaterBeamCondition (ulaSteeringVec M) univ τ P_tot) :
    ∃ (w_star : Fin M → ℂ) (ν_star : ℝ) (K : ℕ) (c : Fin K → ℝ) (z_star : Fin K → Circle),
      K ≤ M ∧ Function.Injective z_star ∧ (∀ i, 0 < c i) ∧
      (∀ i, z_star i ∈ activeLeakageSet (ulaSteeringVec M) univ τ w_star) ∧
      IsCanonicalBeamOptimal a_t (ulaSteeringVec M) univ τ P_tot w_star ∧
      IsBeamDualOptimal a_t (ulaSteeringVec M) univ τ P_tot
        (∑ i : Fin K, ENNReal.ofReal (c i) • Measure.dirac (z_star i)) ν_star ∧
      beamDualFunction a_t (ulaSteeringVec M) univ τ P_tot
        (∑ i : Fin K, ENNReal.ofReal (c i) • Measure.dirac (z_star i)) ν_star =
        canonicalBeamOptimalValue a_t (ulaSteeringVec M) univ τ P_tot := by
  classical
  have ha : ContinuousOn (ulaSteeringVec M) univ := (continuous_ulaSteeringVec M).continuousOn
  obtain ⟨⟨w_star, hw_star⟩, ⟨μ_0, ν_star, hdual, hval_0⟩, _⟩ :=
    exists_primal_dual_optimal_and_strong_duality a_t isCompact_univ ha hslater
  have : IsFiniteMeasure (μ_0.restrict univ) := hdual.1.1
  have : IsFiniteMeasure μ_0 := by rwa [Measure.restrict_univ] at this
  by_cases hall : ∀ z : Circle, ‖star (ulaSteeringVec M z) ⬝ᵥ w_star‖ ^ 2 = τ
  · have hact_univ : activeLeakageSet (ulaSteeringVec M) univ τ w_star = univ := by
      ext z; simp [hall z]
    obtain ⟨hToep, hPsd⟩ := isToeplitz_steeringMomentMatrix_ulaSteeringVec M (μ_0.restrict univ)
    obtain ⟨K, c, z_star, hK, hinj, hc_pos, hmom_eq⟩ :=
      exists_ula_atomic_eq_of_posSemidef_isToeplitz hPsd hToep
    let μ_star : Measure Circle := ∑ i : Fin K, ENNReal.ofReal (c i) • Measure.dirac (z_star i)
    obtain ⟨hrest_star, hfin_star, _, hmom_star⟩ := atomic_sum_restrict_and_moment
      (Finset.univ : Finset (Fin K)) c z_star MeasurableSet.univ (fun i _ ↦ (hc_pos i).le)
      (fun _ _ ↦ mem_univ _) (ulaSteeringVec M)
    have : IsFiniteMeasure (μ_star.restrict univ) := hrest_star.symm ▸ hfin_star
    obtain ⟨_, hg_eq, hopt_star⟩ := isBeamDualOptimal_of_steeringMomentMatrix_eq isCompact_univ ha
      hslater hw_star hdual (by rw [hact_univ]) (by rw [hrest_star, hmom_star, ← hmom_eq])
    exact ⟨w_star, ν_star, K, c, z_star, hK, hinj, hc_pos,
      fun _ ↦ by rw [hact_univ]; exact mem_univ _, hw_star, hopt_star, hg_eq.trans hval_0⟩
  · push Not at hall; obtain ⟨z₀, hz₀_ne⟩ := hall
    have hz₀_lt : ‖star (ulaSteeringVec M z₀) ⬝ᵥ w_star‖ ^ 2 < τ :=
      lt_of_le_of_ne (hw_star.1.1 z₀ (mem_univ z₀)) hz₀_ne
    rcases M with _ | d
    · have h0_lt : (0 : ℝ) < τ := by simpa [ulaSteeringVec] using hz₀_lt
      have hact_emp : activeLeakageSet (ulaSteeringVec 0) univ τ w_star = ∅ := by
        ext z; simp [h0_lt.ne]
      have hrest0 := restrict_eq_restrict_activeLeakageSet isCompact_univ ha hslater hw_star hdual
      rw [Measure.restrict_univ, hact_emp, Measure.restrict_empty] at hrest0
      refine ⟨w_star, ν_star, 0, Fin.elim0, Fin.elim0, le_rfl, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, hw_star, ?_, ?_⟩
      · simpa [← hrest0] using hdual
      · simpa [← hrest0] using hval_0
    · obtain ⟨F, hF_eq, hF_card⟩ :=
        finite_and_card_ula_activeLeakageSet_le (fun z ↦ hw_star.1.1 z (mem_univ z)) hz₀_lt
      have hrest_F : μ_0 = μ_0.restrict (F : Set Circle) := by
        have hr := restrict_eq_restrict_activeLeakageSet isCompact_univ ha hslater hw_star hdual
        rwa [Measure.restrict_univ, hF_eq] at hr
      have : IsFiniteMeasure (μ_0.restrict (F : Set Circle)) := hrest_F ▸ inferInstance
      have hsum_F := restrict_finset_eq_sum_dirac μ_0 F
      let F_pos := F.filter fun z ↦ 0 < μ_0.real {z}
      have hcard_pos : F_pos.card ≤ d + 1 :=
        (Finset.card_filter_le F _).trans (hF_card.trans (Nat.le_succ d))
      let e : Fin F_pos.card ≃ F_pos := F_pos.equivFin.symm
      let z_star : Fin F_pos.card → Circle := fun i ↦ (e i).1
      let c : Fin F_pos.card → ℝ := fun i ↦ μ_0.real {z_star i}
      have hμ_eq : (∑ i : Fin F_pos.card, ENNReal.ofReal (c i) • Measure.dirac (z_star i)) =
          μ_0 := by
        calc (∑ i : Fin F_pos.card, ENNReal.ofReal (c i) • Measure.dirac (z_star i))
            = ∑ z ∈ F_pos, ENNReal.ofReal (μ_0.real {z}) • Measure.dirac z := by
              rw [← Finset.sum_coe_sort F_pos, ← Equiv.sum_comp e]
          _ = μ_0.restrict (F : Set Circle) := hsum_F.symm
          _ = μ_0 := hrest_F.symm
      refine ⟨w_star, ν_star, F_pos.card, c, z_star, hcard_pos,
        Subtype.val_injective.comp e.injective, fun i ↦ (Finset.mem_filter.mp (e i).2).2,
        fun i ↦ by rw [hF_eq, Finset.mem_coe]; exact (Finset.mem_filter.mp (e i).2).1,
        hw_star, ?_, ?_⟩
      · rwa [hμ_eq]
      · rwa [hμ_eq]

/-- Proper-subset sharpness on `Circle` ($M = 2$): on the 3-point cube-root subset
$\mathcal{G} = \{1, e^{2\pi i / 3}, e^{-2\pi i / 3}\} \subsetneq \mathbb{T}$ with
`ulaSteeringVec 2`, target $a_t = [2, 0]^T$, $\tau = 1$, and $P_{\mathrm{tot}} = 10$, every dual
optimizer charges all 3 points with weight $1/3$, so no atomic dual optimizer with $K \le 2 = M$
atoms exists. -/
theorem ula_three_point_subset_requires_three_atoms :
    let z₀ : Circle := 1
    let z₁ : Circle := ⟨(-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I,
      mem_sphere_zero_iff_norm.mpr (by
        rw [Complex.norm_def, show Complex.normSq _ = 1 by
          simp [Complex.normSq_apply]
          linear_combination (1 / 4 : ℝ) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
          Real.sqrt_one])⟩
    let z₂ : Circle := ⟨(-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I,
      mem_sphere_zero_iff_norm.mpr (by
        rw [Complex.norm_def, show Complex.normSq _ = 1 by
          simp [Complex.normSq_apply]
          linear_combination (1 / 4 : ℝ) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
          Real.sqrt_one])⟩
    let G : Set Circle := {z₀, z₁, z₂}
    let a_t : Fin 2 → ℂ := ![2, 0]
    IsCompact G ∧ G ≠ univ ∧ HasSlaterBeamCondition (ulaSteeringVec 2) G 1 10 ∧
      IsCanonicalBeamOptimal a_t (ulaSteeringVec 2) G 1 10 ![1, 0] ∧
      (∀ μ ν, IsBeamDualOptimal a_t (ulaSteeringVec 2) G 1 10 μ ν →
        ν = 0 ∧ μ.real {z₀} = 1 / 3 ∧ μ.real {z₁} = 1 / 3 ∧ μ.real {z₂} = 1 / 3) ∧
      ¬ ∃ (ν : ℝ) (K : ℕ) (c : Fin K → ℝ) (z_pt : Fin K → Circle),
        K ≤ 2 ∧ IsBeamDualOptimal a_t (ulaSteeringVec 2) G 1 10
          (∑ i : Fin K, ENNReal.ofReal (c i) • Measure.dirac (z_pt i)) ν := by
  classical
  intro z₀ z₁ z₂ G a_t
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hz₁_re : (z₁ : ℂ).re = -1 / 2 := by simp [z₁]
  have hz₁_im : (z₁ : ℂ).im = Real.sqrt 3 / 2 := by simp [z₁]
  have hz₂_re : (z₂ : ℂ).re = -1 / 2 := by simp [z₂]
  have hz₂_im : (z₂ : ℂ).im = -(Real.sqrt 3 / 2) := by simp [z₂]
  have hz01 : z₀ ≠ z₁ := fun h ↦ by
    have hr := congrArg (fun z : Circle ↦ (z : ℂ).re) h; simp [z₀, hz₁_re] at hr; norm_num at hr
  have hz02 : z₀ ≠ z₂ := fun h ↦ by
    have hr := congrArg (fun z : Circle ↦ (z : ℂ).re) h; simp [z₀, hz₂_re] at hr; norm_num at hr
  have hz12 : z₁ ≠ z₂ := fun h ↦ by
    have hi := congrArg (fun z : Circle ↦ (z : ℂ).im) h; rw [hz₁_im, hz₂_im] at hi; linarith
  have hG_comp : IsCompact G := ((finite_singleton z₂).insert z₁ |>.insert z₀).isCompact
  have hG_ne_univ : G ≠ univ := by
    let zi : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    intro hu
    rcases (hu ▸ mem_univ zi : zi ∈ G) with h0 | h1 | h2
    · have hr := congrArg (fun z : Circle ↦ (z : ℂ).re) h0; simp [zi, z₀] at hr
    · have hr := congrArg (fun z : Circle ↦ (z : ℂ).re) h1; simp [zi, hz₁_re] at hr; norm_num at hr
    · have hr := congrArg (fun z : Circle ↦ (z : ℂ).re) h2; simp [zi, hz₂_re] at hr; norm_num at hr
  have hslater : HasSlaterBeamCondition (ulaSteeringVec 2) G 1 10 :=
    hasSlaterBeamCondition_of_pos (ulaSteeringVec 2) G zero_lt_one (by norm_num)
  let w_star : Fin 2 → ℂ := ![1, 0]
  have hw_opt : IsCanonicalBeamOptimal a_t (ulaSteeringVec 2) G 1 10 w_star := by
    refine ⟨⟨fun z _ ↦ by simp [w_star, dotProduct, Fin.sum_univ_two],
      by simp [vecNormSq_def, w_star, Fin.sum_univ_two]⟩, fun w ⟨hleak, _⟩ ↦ ?_⟩
    have h0 := hleak z₀ (Or.inl rfl)
    have h1 := hleak z₁ (Or.inr (Or.inl rfl))
    have h2 := hleak z₂ (Or.inr (Or.inr rfl))
    have havg : ‖star (ulaSteeringVec 2 z₀) ⬝ᵥ w‖ ^ 2 + ‖star (ulaSteeringVec 2 z₁) ⬝ᵥ w‖ ^ 2 +
        ‖star (ulaSteeringVec 2 z₂) ⬝ᵥ w‖ ^ 2 = 3 * ‖w 0‖ ^ 2 + 3 * ‖w 1‖ ^ 2 := by
      have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      simp only [← Complex.normSq_eq_norm_sq, dotProduct, Fin.sum_univ_two]
      simp [z₀, Complex.normSq_apply, hz₁_re, hz₁_im, hz₂_re, hz₂_im]
      linear_combination (((w 1).re ^ 2 + (w 1).im ^ 2) / 2) * hs3_sq
    have hw0_sq : ‖w 0‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖w 1‖]
    have hw0_le : ‖w 0‖ ≤ 1 := (abs_le_of_sq_le_sq' hw0_sq zero_le_one).2
    have hre : (star a_t ⬝ᵥ w).re = 2 * (w 0).re := by simp [a_t, dotProduct, Fin.sum_univ_two]
    have hre_star : (star a_t ⬝ᵥ w_star).re = 2 := by
      simp [a_t, w_star, dotProduct, Fin.sum_univ_two]
    linarith [(Complex.re_le_norm (w 0)).trans hw0_le]
  have hdual_weights : ∀ μ ν, IsBeamDualOptimal a_t (ulaSteeringVec 2) G 1 10 μ ν →
      ν = 0 ∧ μ.real {z₀} = 1 / 3 ∧ μ.real {z₁} = 1 / 3 ∧ μ.real {z₂} = 1 / 3 := by
    intro μ ν hdual
    have hkkt := (exists_primal_dual_optimal_and_strong_duality a_t hG_comp
      (continuous_ulaSteeringVec 2).continuousOn hslater).2.2 w_star μ ν hw_opt hdual
    have hw_norm : vecNormSq w_star = 1 := by simp [vecNormSq_def, w_star, Fin.sum_univ_two]
    have hν0 : ν = 0 := by
      have hcs_pow := hkkt.2.1; rw [hw_norm] at hcs_pow; linarith
    have : IsFiniteMeasure (μ.restrict G) := hdual.1.1
    let F3 : Finset Circle := {z₀, z₁, z₂}
    have hGF : (F3 : Set Circle) = G := by simp [F3, G]
    have : IsFiniteMeasure (μ.restrict (F3 : Set Circle)) := hGF ▸ inferInstance
    let F_pos := F3.filter fun z ↦ 0 < μ.real {z}
    obtain ⟨_, _, _, hmom⟩ := atomic_sum_restrict_and_moment F_pos (fun z ↦ μ.real {z}) id
      MeasurableSet.univ (fun z hz ↦ (Finset.mem_filter.mp hz).2.le) (fun _ _ ↦ mem_univ _)
      (ulaSteeringVec 2)
    have hmom_G : steeringMomentMatrix (ulaSteeringVec 2) (μ.restrict G) =
        ∑ z ∈ F3, (μ.real {z} : ℂ) • steeringOuterProd (ulaSteeringVec 2 z) := by
      rw [← hGF, restrict_finset_eq_sum_dirac μ F3]
      change steeringMomentMatrix (ulaSteeringVec 2)
        (∑ z ∈ F_pos, ENNReal.ofReal (μ.real {z}) • Measure.dirac (id z)) = _
      rw [hmom, ← Finset.sum_filter_add_sum_filter_not F3 (fun z ↦ 0 < μ.real {z})]
      have hzero : ∑ z ∈ F3.filter (fun z ↦ ¬ 0 < μ.real {z}),
          (μ.real {z} : ℂ) • steeringOuterProd (ulaSteeringVec 2 z) = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by
          simp [le_antisymm (not_lt.mp (Finset.mem_filter.mp hz).2) measureReal_nonneg]
      rw [hzero, add_zero]; rfl
    have hstat := hkkt.2.2
    rw [hν0, effectiveCovariance_def, Complex.ofReal_zero, zero_smul, add_zero, hmom_G,
      show ∀ f : Circle → Matrix (Fin 2) (Fin 2) ℂ, ∑ z ∈ F3, f z = f z₀ + f z₁ + f z₂ from
        fun f ↦ by simp [F3, hz01, hz02, hz12, add_assoc]] at hstat
    have hc_sum : μ.real {z₀} + μ.real {z₁} + μ.real {z₂} = 1 := by
      have hr := congrArg Complex.re (congrFun hstat 0)
      simp [mulVec, dotProduct, Fin.sum_univ_two, w_star, a_t] at hr; linarith
    have hc_im : μ.real {z₁} = μ.real {z₂} := by
      have hprod : (μ.real {z₁} - μ.real {z₂}) * (Real.sqrt 3 / 2) = 0 := by
        have hi := congrArg Complex.im (congrFun hstat 1)
        simp [mulVec, dotProduct, Fin.sum_univ_two, w_star, a_t, z₀, hz₁_im, hz₂_im] at hi
        linarith
      linarith [(mul_eq_zero.mp hprod).resolve_right (by positivity)]
    have hc_re : μ.real {z₀} - (1 / 2) * μ.real {z₁} - (1 / 2) * μ.real {z₂} = 0 := by
      have hr := congrArg Complex.re (congrFun hstat 1)
      simp [mulVec, dotProduct, Fin.sum_univ_two, w_star, a_t, z₀, hz₁_re, hz₂_re] at hr; linarith
    exact ⟨hν0, by linarith, by linarith, by linarith⟩
  refine ⟨hG_comp, hG_ne_univ, hslater, hw_opt, hdual_weights, ?_⟩
  rintro ⟨ν, K, c, z_pt, hK, hdual⟩
  obtain ⟨_, hc0, hc1, hc2⟩ := hdual_weights _ ν hdual
  let F3 : Finset Circle := {z₀, z₁, z₂}
  have hcard3 : F3.card = 3 := by simp [F3, hz01, hz02, hz12]
  let S_img : Finset Circle := Finset.univ.image z_pt
  have hcard_le : S_img.card ≤ 2 := Finset.card_image_le.trans (by simpa using hK)
  obtain ⟨z_miss, hz_F3, hz_not⟩ :=
    Finset.not_subset.mp (fun hsub ↦ by have := Finset.card_le_card hsub; omega : ¬ F3 ⊆ S_img)
  let μ_atom : Measure Circle := ∑ i : Fin K, ENNReal.ofReal (c i) • Measure.dirac (z_pt i)
  have hmiss0 : ∀ s : Finset (Fin K),
      (∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (z_pt i)) {z_miss} = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i₀ s' hi₀ ih =>
      have hne : z_miss ≠ z_pt i₀ :=
        fun heq ↦ hz_not (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
      simp [Finset.sum_insert hi₀, ih, Measure.dirac_apply' _ (measurableSet_singleton z_miss), hne]
  have hreal0 : μ_atom.real {z_miss} = 0 := by
    simp [Measure.real, μ_atom, hmiss0 Finset.univ]
  simp only [F3, Finset.mem_insert, Finset.mem_singleton] at hz_F3
  rcases hz_F3 with rfl | rfl | rfl <;> linarith

/-! ### 6. Dual-Specialization Bridges to MVDR and Atomic-Penalized LCMV -/

section DualSpecializationBridges

variable {M K : ℕ} {Q : Type*} [MeasurableSpace Q]

/-- Dual-specialization bridge to MVDR: under the normalized uniform ground
measure $|\mathcal{G}|^{-1} \mu_0$ (`0 < μ₀.real G`) and $\nu = 0$, `effectiveCovariance` equals
`spatialCovarianceMatrix a μ₀ G`, and the closed-form dual beamformer coincides with
$\tfrac{1}{2} w_{\mathrm{MVDR}}$. -/
theorem effectiveCovariance_normalized_zero_eq_spatialCovarianceMatrix (a : Q → Fin M → ℂ)
    (μ₀ : Measure Q) (G : Set Q) (hμG : 0 < μ₀.real G) :
    effectiveCovariance a G (ENNReal.ofReal (μ₀.real G)⁻¹ • μ₀) 0 =
        spatialCovarianceMatrix a μ₀ G ∧
      ∀ a_t : Fin M → ℂ,
        ((1 / 2 : ℝ) : ℂ) •
            ((effectiveCovariance a G (ENNReal.ofReal (μ₀.real G)⁻¹ • μ₀) 0)⁻¹ *ᵥ a_t) =
          ((1 / 2 : ℝ) : ℂ) • mvdrWeight (spatialCovarianceMatrix a μ₀ G) a_t := by
  have hcov : effectiveCovariance a G (ENNReal.ofReal (μ₀.real G)⁻¹ • μ₀) 0 =
      spatialCovarianceMatrix a μ₀ G := by
    ext i j
    rw [effectiveCovariance_def, spatialCovarianceMatrix_def, Complex.ofReal_zero, zero_smul,
      add_zero, Measure.restrict_smul, Matrix.smul_apply, steeringMomentMatrix_apply,
      steeringMomentMatrix_apply, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hμG.le)]
  exact ⟨hcov, fun a_t ↦ by rw [hcov, mvdrWeight_def]⟩

/-- When $R_g = |\mathcal{G}|^{-1} \int_{\mathcal{G}} a(q) a(q)^H\, d\mu_0(q)$ is positive definite
and `0 < μ₀.real G`, $w = \tfrac{1}{2} w_{\mathrm{MVDR}}$ is the unique maximizer of the
beamforming Lagrangian at $(|\mathcal{G}|^{-1} \mu_0, 0)$. -/
theorem isMax_beamLagrangian_normalized_zero_iff_mvdrWeight (a_t : Fin M → ℂ)
    {a : Q → Fin M → ℂ} {μ₀ : Measure Q} {G : Set Q} (τ P_tot : ℝ) (hμG : 0 < μ₀.real G)
    (hRg : (spatialCovarianceMatrix a μ₀ G).PosDef) (w : Fin M → ℂ) :
    (∀ u, beamLagrangian a_t a G τ P_tot u (ENNReal.ofReal (μ₀.real G)⁻¹ • μ₀) 0 ≤
        beamLagrangian a_t a G τ P_tot w (ENNReal.ofReal (μ₀.real G)⁻¹ • μ₀) 0) ↔
      w = ((1 / 2 : ℝ) : ℂ) • mvdrWeight (spatialCovarianceMatrix a μ₀ G) a_t := by
  obtain ⟨hcov, hmvdr⟩ := effectiveCovariance_normalized_zero_eq_spatialCovarianceMatrix a μ₀ G hμG
  rw [isMax_beamLagrangian_iff_of_posDef (hcov.symm ▸ hRg) w, hmvdr a_t]

/-- Dual-specialization bridge to atomic-penalized LCMV: superposing the
normalized continuous ground measure $|\mathcal{G}|^{-1} \mu_0$ with a discrete atomic penalty
$\sum_{i=1}^K \mu_i \delta_{q_i}$ ($q_i \in \mathcal{G}$, $\mu_i \ge 0$) at $\nu = 0$ yields
`atomicPenalizedCovariance (spatialCovarianceMatrix a μ₀ G) a q_atom μ_pen`. -/
theorem effectiveCovariance_add_atomic_eq_atomicPenalizedCovariance [MeasurableSingletonClass Q]
    {a : Q → Fin M → ℂ} {μ₀ : Measure Q} {G : Set Q} (hG_meas : MeasurableSet G)
    (ha : ∀ m n, IntegrableOn (fun q ↦ a q m * star (a q n)) G μ₀) (hμG : 0 < μ₀.real G)
    {q_atom : Fin K → Q} (hq : ∀ i, q_atom i ∈ G) {μ_pen : Fin K → ℝ}
    (hμ_pen : ∀ i, 0 ≤ μ_pen i) :
    effectiveCovariance a G
        (ENNReal.ofReal (μ₀.real G)⁻¹ • μ₀ +
          ∑ i : Fin K, ENNReal.ofReal (μ_pen i) • Measure.dirac (q_atom i)) 0 =
      atomicPenalizedCovariance (spatialCovarianceMatrix a μ₀ G) a q_atom μ_pen := by
  let μ_cont : Measure Q := ENNReal.ofReal (μ₀.real G)⁻¹ • μ₀
  let μ_atom : Measure Q := ∑ i : Fin K, ENNReal.ofReal (μ_pen i) • Measure.dirac (q_atom i)
  obtain ⟨hrest_atom, _, _, hmom_atom⟩ := atomic_sum_restrict_and_moment
    (Finset.univ : Finset (Fin K)) μ_pen q_atom hG_meas (fun i _ ↦ hμ_pen i) (fun i _ ↦ hq i) a
  have hint_atom : ∀ (s : Finset (Fin K)) (m n : Fin M),
      Integrable (fun q ↦ a q m * star (a q n))
        (∑ i ∈ s, ENNReal.ofReal (μ_pen i) • Measure.dirac (q_atom i)) := by
    intro s m n; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i₀ s' hi₀ ih =>
      rw [Finset.sum_insert hi₀]
      exact ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure ih
  have hint_cont : ∀ m n : Fin M,
      Integrable (fun q ↦ a q m * star (a q n)) (μ_cont.restrict G) := fun m n ↦ by
    rw [Measure.restrict_smul]; exact (ha m n).smul_measure ENNReal.ofReal_ne_top
  have hcov_cont := (effectiveCovariance_normalized_zero_eq_spatialCovarianceMatrix a μ₀ G hμG).1
  rw [effectiveCovariance_def, Complex.ofReal_zero, zero_smul, add_zero] at hcov_cont
  ext m n
  rw [effectiveCovariance_def, Complex.ofReal_zero, zero_smul, add_zero, Measure.restrict_add,
    hrest_atom, steeringMomentMatrix_apply,
    integral_add_measure (hint_cont m n) (hint_atom Finset.univ m n),
    ← steeringMomentMatrix_apply a (μ_cont.restrict G) m n, hcov_cont,
    ← steeringMomentMatrix_apply a μ_atom m n, hmom_atom, atomicPenalizedCovariance_def,
    Matrix.add_apply]

/-- End-to-end dual penalty-limit specialization to LCMV:
as each atomic dual weight $\mu_i \to +\infty$ along a filter $l$, the target-normalized dual
beamformer generated by `effectiveCovariance` on $|\mathcal{G}|^{-1} \mu_0 + \sum_{i=1}^K \mu_i
\delta_{q_i}$ at $\nu = 0$ converges to `lcmvWeight`. -/
theorem tendsto_effectiveCovariance_beamformer_lcmvWeight [MeasurableSingletonClass Q]
    {α : Type*} {l : Filter α} {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {μ₀ : Measure Q} {G : Set Q}
    (hG_meas : MeasurableSet G) (ha : ∀ m n, IntegrableOn (fun q ↦ a q m * star (a q n)) G μ₀)
    (hμG : 0 < μ₀.real G) {q_atom : Fin K → Q} (hq : ∀ i, q_atom i ∈ G)
    (hRg : (spatialCovarianceMatrix a μ₀ G).PosDef)
    (hGram : ((lcmvConstraintMatrix a_t a q_atom)ᴴ * (spatialCovarianceMatrix a μ₀ G)⁻¹ *
      lcmvConstraintMatrix a_t a q_atom).PosDef)
    {μ_pen : α → Fin K → ℝ} (hμ_pen : ∀ i, Tendsto (fun x ↦ μ_pen x i) l atTop) :
    Tendsto (fun x ↦
        let R_eff := effectiveCovariance a G
          (ENNReal.ofReal (μ₀.real G)⁻¹ • μ₀ +
            ∑ i : Fin K, ENNReal.ofReal (μ_pen x i) • Measure.dirac (q_atom i)) 0
        (star a_t ⬝ᵥ (R_eff⁻¹ *ᵥ a_t))⁻¹ • (R_eff⁻¹ *ᵥ a_t)) l
      (𝓝 (lcmvWeight (spatialCovarianceMatrix a μ₀ G)
        (lcmvConstraintMatrix a_t a q_atom) (lcmvResponseVec K))) := by
  refine (tendsto_atomicPenalizedBeamformer hRg hGram hμ_pen).congr' ?_
  filter_upwards [eventually_all.mpr fun i ↦ (hμ_pen i).eventually_gt_atTop 0] with x hx
  have hcov := effectiveCovariance_add_atomic_eq_atomicPenalizedCovariance hG_meas ha hμG hq
    (fun i ↦ (hx i).le)
  simp only [atomicPenalizedBeamformer_def, hcov]

end DualSpecializationBridges

end Papers.arxiv_2607_10764
