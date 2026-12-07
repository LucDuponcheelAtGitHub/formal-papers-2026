module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "From Transition-State
   Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical Reaction Dynamics",
   arXiv:2609.14378 (v2), https://arxiv.org/abs/2609.14378. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.WeightedNorm
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Dynamics.Flow.Variational

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions and General Properties of Lagrangian Betweenness

This module formalizes Section 2 ("What Lagrangian betweenness measures") and Appendix B.5
("Coordinate change and the stretching norm") of Stephen Wiggins, *From Transition-State Geometry
to Gap Times: What Lagrangian Betweenness Measures in Chemical Reaction Dynamics*
(`arXiv:2609.14378v2`).

## Main declarations

- `Papers.«arxiv-2609.14378».sigmaMax`: largest stretching factor (operator norm / top singular
  value) of a continuous linear endomorphism, bridged to `sSup` on the unit sphere,
  `ContinuousLinearMap.singularValue`, `Matrix.singularValue`, and `Matrix.spectralNorm`.
- `Papers.«arxiv-2609.14378».nonautTangentMap`, `Papers.«arxiv-2609.14378».stretchFwd`,
  `Papers.«arxiv-2609.14378».stretchBwd`, `Papers.«arxiv-2609.14378».ftleFwd`,
  `Papers.«arxiv-2609.14378».ftleBwd`, `Papers.«arxiv-2609.14378».splitProduct`,
  `Papers.«arxiv-2609.14378».lagrangianBetweenness`: two-time tangent map, forward and backward
  stretching factors, finite-time Lyapunov exponents (reusing `Matrix.ftle`), split product, and
  nonautonomous Lagrangian betweenness.
- `Papers.«arxiv-2609.14378».autoTangentMap`, `Papers.«arxiv-2609.14378».autoStretchFwd`,
  `Papers.«arxiv-2609.14378».autoStretchBwd`, `Papers.«arxiv-2609.14378».autoSplitProduct`,
  `Papers.«arxiv-2609.14378».autoLagrangianBetweenness`: autonomous specializations and the
  reduction theorem `lagrangianBetweenness_of_autonomous`.
- `Papers.«arxiv-2609.14378».fderiv_conjMap`,
  `Papers.«arxiv-2609.14378».autoLagrangianBetweenness_conj_isometry`,
  `Papers.«arxiv-2609.14378».exists_symplectic_not_preserving_sigmaMax`: smooth coordinate-change
  transformation law for tangent maps, invariance of LB under orthogonal changes of coordinates,
  and an explicit symplectic non-orthogonal witness changing `sigmaMax`.

## Source correspondence

- `LB_HCN_arxiv_v2.tex` (v1):
  - Eq. (82) (`\label{eq:tangentmap}`): `nonautTangentMap`.
  - Eq. (87) (`\label{eq:sigmamax}`): `sigmaMax`, `sigmaMax_eq_sSup_unitSphere`,
    `sigmaMax_eq_attained_unitSphere`, `sigmaMax_eq_singularValue_zero`,
    `sigmaMax_toEuclideanCLM_eq_matrixSingularValue`, `abs_sigmaMax_sub_le`.
  - Eqs. (95)-(96) (`\label{eq:stretchfactors}`): `stretchFwd`, `stretchBwd`.
  - Eqs. (102)-(106) (`\label{eq:ftledefs}`): `ftleFwd`, `ftleBwd`,
    `stretchFwd_eq_exp_ftleFwd`, `stretchBwd_eq_exp_ftleBwd`.
  - Eqs. (120)-(143) (`\label{eq:splitproduct}`, `\label{eq:LBprocess}`, `\label{eq:LB}`,
    `\label{eq:LBftleform}`): `splitProduct`, `lagrangianBetweenness`,
    `autoLagrangianBetweenness`, `lagrangianBetweenness_of_autonomous`, `splitProduct_eq_exp_ftle`.
  - Sec. 2.4 (`\label{sec:metric}`) & App. B.5 Eq. (939) (`\label{eq:coordchange}`):
    `fderiv_conjMap`, `autoLagrangianBetweenness_conj_isometry`,
    `exists_symplectic_not_preserving_sigmaMax`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_14378

/-! ### Largest Stretching Factor and Singular Value Bridges -/

section SigmaMax

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The largest stretching factor `σ_max(M)` of a continuous linear map `M : E →L[ℝ] E`, given
by the operator norm `‖M‖` (matching `max_{‖v‖=1} ‖M v‖` and the top singular value). -/
noncomputable def sigmaMax (M : E →L[ℝ] E) : ℝ := ‖M‖

/-- Definitional unfolding of `sigmaMax`. -/
theorem sigmaMax_def (M : E →L[ℝ] E) : sigmaMax M = ‖M‖ := by rw [sigmaMax]

@[simp]
theorem sigmaMax_zero : sigmaMax (0 : E →L[ℝ] E) = 0 := by
  rw [sigmaMax_def, norm_zero]

theorem sigmaMax_nonneg (M : E →L[ℝ] E) : 0 ≤ sigmaMax M := by
  rw [sigmaMax_def]; exact norm_nonneg M

@[simp]
theorem sigmaMax_id [Nontrivial E] : sigmaMax (ContinuousLinearMap.id ℝ E) = 1 := by
  simp [sigmaMax_def]

theorem norm_apply_le_sigmaMax_mul (M : E →L[ℝ] E) (v : E) : ‖M v‖ ≤ sigmaMax M * ‖v‖ := by
  rw [sigmaMax_def]; exact M.le_opNorm v

theorem sigmaMax_le_iff {M : E →L[ℝ] E} {c : ℝ} (hc : 0 ≤ c) :
    sigmaMax M ≤ c ↔ ∀ v : E, ‖M v‖ ≤ c * ‖v‖ := by
  rw [sigmaMax_def]; exact ContinuousLinearMap.opNorm_le_iff hc

theorem sigmaMax_mul_le (M N : E →L[ℝ] E) :
    sigmaMax (M.comp N) ≤ sigmaMax M * sigmaMax N := by
  rw [sigmaMax_def, sigmaMax_def, sigmaMax_def]
  exact ContinuousLinearMap.opNorm_comp_le M N

/-- Operator-norm Lipschitz continuity of `sigmaMax` (used in Appendix A of the source). -/
theorem abs_sigmaMax_sub_le (M N : E →L[ℝ] E) : |sigmaMax M - sigmaMax N| ≤ ‖M - N‖ := by
  rw [sigmaMax_def, sigmaMax_def]
  exact abs_norm_sub_norm_le M N

/-- Supremum characterization over the unit sphere `{v | ‖v‖ = 1}` for nontrivial spaces. -/
theorem sigmaMax_eq_sSup_unitSphere [Nontrivial E] (M : E →L[ℝ] E) :
    sigmaMax M = sSup {r : ℝ | ∃ v : E, ‖v‖ = 1 ∧ ‖M v‖ = r} := by
  let S : Set ℝ := {r : ℝ | ∃ v : E, ‖v‖ = 1 ∧ ‖M v‖ = r}
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let u₀ : E := ‖u‖⁻¹ • u
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, hu_pos.ne']
  have hS_ne : S.Nonempty := ⟨‖M u₀‖, u₀, hu₀, rfl⟩
  have hS_bdd : BddAbove S := ⟨sigmaMax M, by
    rintro _ ⟨v, hv, rfl⟩
    simpa [hv] using norm_apply_le_sigmaMax_mul M v⟩
  have hsSup_nn : 0 ≤ sSup S :=
    le_trans (norm_nonneg _) (le_csSup hS_bdd ⟨u₀, hu₀, rfl⟩)
  refine le_antisymm ?_ (csSup_le hS_ne ?_)
  · refine (sigmaMax_le_iff hsSup_nn).mpr fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : E := ‖v‖⁻¹ • v
      have hw : ‖w‖ = 1 := by simp [w, norm_smul, hv_pos.ne']
      have hle : ‖M w‖ ≤ sSup S := le_csSup hS_bdd ⟨w, hw, rfl⟩
      have hMw : ‖M w‖ = ‖v‖⁻¹ * ‖M v‖ := by
        simp [w, map_smul, norm_smul]
      rw [hMw, inv_mul_le_iff₀ hv_pos] at hle
      simpa [mul_comm] using hle
  · rintro _ ⟨v, hv, rfl⟩
    simpa [hv] using norm_apply_le_sigmaMax_mul M v

/-- In finite dimensions, `sigmaMax M` is attained at a unit vector on the sphere. -/
theorem sigmaMax_eq_attained_unitSphere [FiniteDimensional ℝ E] [Nontrivial E] (M : E →L[ℝ] E) :
    ∃ v : E, ‖v‖ = 1 ∧ ‖M v‖ = sigmaMax M := by
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hne : (Metric.sphere (0 : E) 1).Nonempty :=
    ⟨‖u‖⁻¹ • u, by simp [norm_smul, norm_ne_zero_iff.mpr hu]⟩
  have hcont : ContinuousOn (fun v : E ↦ ‖M v‖) (Metric.sphere (0 : E) 1) :=
    (continuous_norm.comp M.continuous).continuousOn
  obtain ⟨v, hv_mem, hv_max⟩ := hcomp.exists_isMaxOn hne hcont
  have hv1 : ‖v‖ = 1 := by simpa using hv_mem
  refine ⟨v, hv1, ?_⟩
  rw [sigmaMax_eq_sSup_unitSphere]
  have hmem : ‖M v‖ ∈ {r : ℝ | ∃ w : E, ‖w‖ = 1 ∧ ‖M w‖ = r} := ⟨v, hv1, rfl⟩
  have hle : ∀ r ∈ {r : ℝ | ∃ w : E, ‖w‖ = 1 ∧ ‖M w‖ = r}, r ≤ ‖M v‖ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hv_max (by simpa using hw)
  exact le_antisymm (le_csSup ⟨‖M v‖, hle⟩ hmem) (csSup_le ⟨‖M v‖, hmem⟩ hle)

/-- Bridge to TauCeti's zeroth approximation/singular value
`ContinuousLinearMap.singularValue 0`. -/
theorem sigmaMax_eq_singularValue_zero (M : E →L[ℝ] E) :
    sigmaMax M = (M.singularValue 0 : ℝ) := by
  simp [sigmaMax_def, ContinuousLinearMap.singularValue_zero]

/-- Bridge to PaperLib's `Matrix.singularValue 0` and `Matrix.spectralNorm`. -/
theorem sigmaMax_toEuclideanCLM_eq_matrixSingularValue {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = A.singularValue 0 ∧
      sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = Matrix.spectralNorm A := by
  have hspec : sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = Matrix.spectralNorm A := by
    rw [sigmaMax_def, Matrix.spectralNorm_def]
    rfl
  exact ⟨hspec.trans (Matrix.singularValue_zero_eq_spectralNorm A).symm, hspec⟩

/-- Conjugating by linear isometries preserves `sigmaMax`. -/
theorem sigmaMax_conj_isometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U V : E ≃ₗᵢ[ℝ] F) (M : E →L[ℝ] E) :
    sigmaMax ((U : E →L[ℝ] F).comp (M.comp (V.symm : F →L[ℝ] E))) = sigmaMax M := by
  refine le_antisymm ?_ ?_
  · refine (sigmaMax_le_iff (sigmaMax_nonneg M)).mpr fun w ↦ ?_
    have hU : ‖((U : E →L[ℝ] F).comp (M.comp (V.symm : F →L[ℝ] E))) w‖ = ‖M (V.symm w)‖ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact U.norm_map _
    have hV : ‖V.symm w‖ = ‖w‖ := V.symm.norm_map w
    rw [hU, ← hV]
    exact norm_apply_le_sigmaMax_mul M (V.symm w)
  · refine (sigmaMax_le_iff (sigmaMax_nonneg _)).mpr fun v ↦ ?_
    have h1 := norm_apply_le_sigmaMax_mul
      ((U : E →L[ℝ] F).comp (M.comp (V.symm : F →L[ℝ] E))) (V v)
    have hU : ‖((U : E →L[ℝ] F).comp (M.comp (V.symm : F →L[ℝ] E))) (V v)‖ = ‖M v‖ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      calc ‖(U : E →L[ℝ] F) (M ((V.symm : F →L[ℝ] E) (V v)))‖
          = ‖M ((V.symm : F →L[ℝ] E) (V v))‖ := U.norm_map _
        _ = ‖M v‖ := by congr 2; exact V.symm_apply_apply v
    simpa [hU, V.norm_map v] using h1

end SigmaMax

/-! ### Block-Diagonal Euclidean Operator Norm -/

section BlockDiag

/-- On a disjoint-sum Euclidean space `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`, a block-diagonal linear map
has `sigmaMax` equal to the maximum of the two block `sigmaMax` values. -/
theorem sigmaMax_blockDiagonal {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) :
    sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks M₁ 0 0 M₂)) =
      max (sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) M₁))
          (sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) M₂)) := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks M₁ 0 0 M₂)
  set T₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) M₁
  set T₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) M₂
  have heval (v : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :
      let v₁ : EuclideanSpace ℝ ι₁ := WithLp.toLp 2 (fun i ↦ v (Sum.inl i))
      let v₂ : EuclideanSpace ℝ ι₂ := WithLp.toLp 2 (fun j ↦ v (Sum.inr j))
      ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 ∧
        ‖T v‖ ^ 2 = ‖T₁ v₁‖ ^ 2 + ‖T₂ v₂‖ ^ 2 := by
    intro v₁ v₂
    have hv : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]
      rfl
    have hTv : ‖T v‖ ^ 2 = ‖T₁ v₁‖ ^ 2 + ‖T₂ v₂‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcoord : (T v).ofLp (Sum.inl i) = (T₁ v₁).ofLp i := by
          change ((Matrix.fromBlocks M₁ 0 0 M₂) *ᵥ v.ofLp) (Sum.inl i) = (M₁ *ᵥ v₁.ofLp) i
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v₁]
        rw [hcoord]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcoord : (T v).ofLp (Sum.inr j) = (T₂ v₂).ofLp j := by
          change ((Matrix.fromBlocks M₁ 0 0 M₂) *ᵥ v.ofLp) (Sum.inr j) = (M₂ *ᵥ v₂.ofLp) j
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v₂]
        rw [hcoord]
    exact ⟨hv, hTv⟩
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (sigmaMax_le_iff (le_max_of_le_left (sigmaMax_nonneg T₁))).mpr fun v ↦ ?_
    obtain ⟨hv, hTv⟩ := heval v
    set v₁ : EuclideanSpace ℝ ι₁ := WithLp.toLp 2 (fun i ↦ v (Sum.inl i))
    set v₂ : EuclideanSpace ℝ ι₂ := WithLp.toLp 2 (fun j ↦ v (Sum.inr j))
    set m := max (sigmaMax T₁) (sigmaMax T₂)
    have h1 : ‖T₁ v₁‖ ^ 2 ≤ m ^ 2 * ‖v₁‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_apply_le_sigmaMax_mul T₁ v₁).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
    have h2 : ‖T₂ v₂‖ ^ 2 ≤ m ^ 2 * ‖v₂‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_apply_le_sigmaMax_mul T₂ v₂).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
    have hsq : ‖T v‖ ^ 2 ≤ (m * ‖v‖) ^ 2 := by
      calc ‖T v‖ ^ 2 = ‖T₁ v₁‖ ^ 2 + ‖T₂ v₂‖ ^ 2 := hTv
        _ ≤ m ^ 2 * ‖v₁‖ ^ 2 + m ^ 2 * ‖v₂‖ ^ 2 := add_le_add h1 h2
        _ = m ^ 2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by ring
        _ = (m * ‖v‖) ^ 2 := by rw [← hv, mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_of_le_left (sigmaMax_nonneg T₁))
      (norm_nonneg _))).mp hsq
  · refine (sigmaMax_le_iff (sigmaMax_nonneg T)).mpr fun v₁ ↦ ?_
    let v : EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
      WithLp.toLp 2 (Sum.elim (fun i ↦ v₁ i) (fun _ ↦ 0))
    obtain ⟨hv, hTv⟩ := heval v
    have hv₁_eq : (WithLp.toLp 2 (fun i ↦ v (Sum.inl i)) : EuclideanSpace ℝ ι₁) = v₁ := by
      ext i; rfl
    have hv₂_eq : (WithLp.toLp 2 (fun j ↦ v (Sum.inr j)) : EuclideanSpace ℝ ι₂) = 0 := by
      ext j; rfl
    have hnorm : ‖v‖ = ‖v₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simpa [hv₁_eq, hv₂_eq] using hv
    have hTnorm : ‖T v‖ = ‖T₁ v₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simpa [hv₁_eq, hv₂_eq] using hTv
    simpa [hnorm, hTnorm] using norm_apply_le_sigmaMax_mul T v
  · refine (sigmaMax_le_iff (sigmaMax_nonneg T)).mpr fun v₂ ↦ ?_
    let v : EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun j ↦ v₂ j))
    obtain ⟨hv, hTv⟩ := heval v
    have hv₁_eq : (WithLp.toLp 2 (fun i ↦ v (Sum.inl i)) : EuclideanSpace ℝ ι₁) = 0 := by
      ext i; rfl
    have hv₂_eq : (WithLp.toLp 2 (fun j ↦ v (Sum.inr j)) : EuclideanSpace ℝ ι₂) = v₂ := by
      ext j; rfl
    have hnorm : ‖v‖ = ‖v₂‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simpa [hv₁_eq, hv₂_eq] using hv
    have hTnorm : ‖T v‖ = ‖T₂ v₂‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simpa [hv₁_eq, hv₂_eq] using hTv
    simpa [hnorm, hTnorm] using norm_apply_le_sigmaMax_mul T v

end BlockDiag

/-! ### Stretching Factors, FTLEs, and Lagrangian Betweenness -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonautonomous tangent map `M(t, t₀; z₀) = D_{z₀} Φ(t, t₀; z₀)`. -/
noncomputable def nonautTangentMap (Φ : ℝ → ℝ → E → E) (t t₀ : ℝ) (z₀ : E) : E →L[ℝ] E :=
  fderiv ℝ (Φ t t₀) z₀

/-- Definitional unfolding of `nonautTangentMap`. -/
theorem nonautTangentMap_def (Φ : ℝ → ℝ → E → E) (t t₀ : ℝ) (z₀ : E) :
    nonautTangentMap Φ t t₀ z₀ = fderiv ℝ (Φ t t₀) z₀ := by rw [nonautTangentMap]

/-- Forward stretching factor `S₊(z, t; T) = σ_max(D_z Φ(t + T, t; z))`. -/
noncomputable def stretchFwd (Φ : ℝ → ℝ → E → E) (z : E) (t T : ℝ) : ℝ :=
  sigmaMax (nonautTangentMap Φ (t + T) t z)

/-- Definitional unfolding of `stretchFwd`. -/
theorem stretchFwd_def (Φ : ℝ → ℝ → E → E) (z : E) (t T : ℝ) :
    stretchFwd Φ z t T = sigmaMax (nonautTangentMap Φ (t + T) t z) := by rw [stretchFwd]

/-- Backward stretching factor `S₋(z, t; T) = σ_max(D_z Φ(t - T, t; z))`. -/
noncomputable def stretchBwd (Φ : ℝ → ℝ → E → E) (z : E) (t T : ℝ) : ℝ :=
  sigmaMax (nonautTangentMap Φ (t - T) t z)

/-- Definitional unfolding of `stretchBwd`. -/
theorem stretchBwd_def (Φ : ℝ → ℝ → E → E) (z : E) (t T : ℝ) :
    stretchBwd Φ z t T = sigmaMax (nonautTangentMap Φ (t - T) t z) := by rw [stretchBwd]

/-- Forward finite-time Lyapunov exponent `λ_f(z, t; T) = T⁻¹ ln S₊(z, t; T)`, reusing
`Matrix.ftle`. -/
noncomputable def ftleFwd (Φ : ℝ → ℝ → E → E) (z : E) (t T : ℝ) : ℝ :=
  Matrix.ftle (stretchFwd Φ z t T) T

/-- Definitional unfolding of `ftleFwd`. -/
theorem ftleFwd_def (Φ : ℝ → ℝ → E → E) (z : E) (t T : ℝ) :
    ftleFwd Φ z t T = Real.log (stretchFwd Φ z t T) / T := by
  rw [ftleFwd, Matrix.ftle_def]

/-- Backward finite-time Lyapunov exponent `λ_b(z, t; T) = T⁻¹ ln S₋(z, t; T)`, reusing
`Matrix.ftle`. -/
noncomputable def ftleBwd (Φ : ℝ → ℝ → E → E) (z : E) (t T : ℝ) : ℝ :=
  Matrix.ftle (stretchBwd Φ z t T) T

/-- Definitional unfolding of `ftleBwd`. -/
theorem ftleBwd_def (Φ : ℝ → ℝ → E → E) (z : E) (t T : ℝ) :
    ftleBwd Φ z t T = Real.log (stretchBwd Φ z t T) / T := by
  rw [ftleBwd, Matrix.ftle_def]

theorem stretchFwd_eq_exp_ftleFwd {Φ : ℝ → ℝ → E → E} {z : E} {t T : ℝ}
    (hS : 0 < stretchFwd Φ z t T) (hT : 0 < T) :
    Real.exp (T * ftleFwd Φ z t T) = stretchFwd Φ z t T :=
  Matrix.exp_mul_ftle hS hT

theorem stretchBwd_eq_exp_ftleBwd {Φ : ℝ → ℝ → E → E} {z : E} {t T : ℝ}
    (hS : 0 < stretchBwd Φ z t T) (hT : 0 < T) :
    Real.exp (T * ftleBwd Φ z t T) = stretchBwd Φ z t T :=
  Matrix.exp_mul_ftle hS hT

/-- Split-time stretching product `β(z; t₀, s, τ) = S₋(z, t₀ + s; s) * S₊(z, t₀ + s; τ - s)`. -/
noncomputable def splitProduct (Φ : ℝ → ℝ → E → E) (z : E) (t₀ s τ : ℝ) : ℝ :=
  stretchBwd Φ z (t₀ + s) s * stretchFwd Φ z (t₀ + s) (τ - s)

/-- Definitional unfolding of `splitProduct`. -/
theorem splitProduct_def (Φ : ℝ → ℝ → E → E) (z : E) (t₀ s τ : ℝ) :
    splitProduct Φ z t₀ s τ =
      stretchBwd Φ z (t₀ + s) s * stretchFwd Φ z (t₀ + s) (τ - s) := by rw [splitProduct]

theorem splitProduct_nonneg (Φ : ℝ → ℝ → E → E) (z : E) (t₀ s τ : ℝ) :
    0 ≤ splitProduct Φ z t₀ s τ := by
  rw [splitProduct_def]
  exact mul_nonneg (sigmaMax_nonneg _) (sigmaMax_nonneg _)

/-- Exponential FTLE representation of the split product for `0 < s < τ`. -/
theorem splitProduct_eq_exp_ftle {Φ : ℝ → ℝ → E → E} {z : E} {t₀ s τ : ℝ}
    (hs : 0 < s) (hsτ : s < τ)
    (hSb : 0 < stretchBwd Φ z (t₀ + s) s)
    (hSf : 0 < stretchFwd Φ z (t₀ + s) (τ - s)) :
    splitProduct Φ z t₀ s τ =
      Real.exp (s * ftleBwd Φ z (t₀ + s) s +
        (τ - s) * ftleFwd Φ z (t₀ + s) (τ - s)) := by
  rw [splitProduct_def, Real.exp_add, stretchBwd_eq_exp_ftleBwd hSb hs,
    stretchFwd_eq_exp_ftleFwd hSf (sub_pos.mpr hsτ)]

/-- Nonautonomous Lagrangian betweenness `B^L(z; t₀, τ) = τ⁻¹ ∫₀^τ β(z; t₀, s, τ) ds`. -/
noncomputable def lagrangianBetweenness (Φ : ℝ → ℝ → E → E) (z : E) (t₀ τ : ℝ) : ℝ :=
  τ⁻¹ * ∫ s in (0 : ℝ)..τ, splitProduct Φ z t₀ s τ

/-- Definitional unfolding of `lagrangianBetweenness`. -/
theorem lagrangianBetweenness_def (Φ : ℝ → ℝ → E → E) (z : E) (t₀ τ : ℝ) :
    lagrangianBetweenness Φ z t₀ τ =
      τ⁻¹ * ∫ s in (0 : ℝ)..τ, splitProduct Φ z t₀ s τ := by rw [lagrangianBetweenness]

/-- Autonomous tangent map `D_z Φ^T(z)`. -/
noncomputable def autoTangentMap (φ : ℝ → E → E) (T : ℝ) (z : E) : E →L[ℝ] E :=
  fderiv ℝ (φ T) z

/-- Definitional unfolding of `autoTangentMap`. -/
theorem autoTangentMap_def (φ : ℝ → E → E) (T : ℝ) (z : E) :
    autoTangentMap φ T z = fderiv ℝ (φ T) z := by rw [autoTangentMap]

/-- Autonomous forward stretching factor `S₊(z; T) = σ_max(D_z Φ^T(z))`. -/
noncomputable def autoStretchFwd (φ : ℝ → E → E) (z : E) (T : ℝ) : ℝ :=
  sigmaMax (autoTangentMap φ T z)

/-- Definitional unfolding of `autoStretchFwd`. -/
theorem autoStretchFwd_def (φ : ℝ → E → E) (z : E) (T : ℝ) :
    autoStretchFwd φ z T = sigmaMax (autoTangentMap φ T z) := by rw [autoStretchFwd]

/-- Autonomous backward stretching factor `S₋(z; T) = σ_max(D_z Φ^{-T}(z))`. -/
noncomputable def autoStretchBwd (φ : ℝ → E → E) (z : E) (T : ℝ) : ℝ :=
  sigmaMax (autoTangentMap φ (-T) z)

/-- Definitional unfolding of `autoStretchBwd`. -/
theorem autoStretchBwd_def (φ : ℝ → E → E) (z : E) (T : ℝ) :
    autoStretchBwd φ z T = sigmaMax (autoTangentMap φ (-T) z) := by rw [autoStretchBwd]

/-- Autonomous split product `S₋(z; s) * S₊(z; τ - s)`. -/
noncomputable def autoSplitProduct (φ : ℝ → E → E) (z : E) (s τ : ℝ) : ℝ :=
  autoStretchBwd φ z s * autoStretchFwd φ z (τ - s)

/-- Definitional unfolding of `autoSplitProduct`. -/
theorem autoSplitProduct_def (φ : ℝ → E → E) (z : E) (s τ : ℝ) :
    autoSplitProduct φ z s τ = autoStretchBwd φ z s * autoStretchFwd φ z (τ - s) := by
  rw [autoSplitProduct]

theorem autoSplitProduct_nonneg (φ : ℝ → E → E) (z : E) (s τ : ℝ) :
    0 ≤ autoSplitProduct φ z s τ := by
  rw [autoSplitProduct_def]
  exact mul_nonneg (sigmaMax_nonneg _) (sigmaMax_nonneg _)

/-- Autonomous Lagrangian betweenness `B^L(z; τ) = τ⁻¹ ∫₀^τ S₋(z; s) S₊(z; τ - s) ds`. -/
noncomputable def autoLagrangianBetweenness (φ : ℝ → E → E) (z : E) (τ : ℝ) : ℝ :=
  τ⁻¹ * ∫ s in (0 : ℝ)..τ, autoSplitProduct φ z s τ

/-- Definitional unfolding of `autoLagrangianBetweenness`. -/
theorem autoLagrangianBetweenness_def (φ : ℝ → E → E) (z : E) (τ : ℝ) :
    autoLagrangianBetweenness φ z τ =
      τ⁻¹ * ∫ s in (0 : ℝ)..τ, autoSplitProduct φ z s τ := by rw [autoLagrangianBetweenness]

/-- Reduction of nonautonomous Lagrangian betweenness to autonomous form when
`Φ(t, t₀; z) = φ(t - t₀)(z)`. -/
theorem lagrangianBetweenness_of_autonomous {Φ : ℝ → ℝ → E → E} {φ : ℝ → E → E}
    (hauto : ∀ t t₀ z, Φ t t₀ z = φ (t - t₀) z) (z : E) (t₀ τ : ℝ) :
    lagrangianBetweenness Φ z t₀ τ = autoLagrangianBetweenness φ z τ := by
  have hfwd : ∀ t T, stretchFwd Φ z t T = autoStretchFwd φ z T := fun t T ↦ by
    have hfun : Φ (t + T) t = φ T := funext fun y ↦ by
      simpa [add_sub_cancel_left] using hauto (t + T) t y
    rw [stretchFwd_def, autoStretchFwd_def, nonautTangentMap_def, autoTangentMap_def, hfun]
  have hbwd : ∀ t T, stretchBwd Φ z t T = autoStretchBwd φ z T := fun t T ↦ by
    have hfun : Φ (t - T) t = φ (-T) := funext fun y ↦ by
      have : t - T - t = -T := by ring
      simpa [this] using hauto (t - T) t y
    rw [stretchBwd_def, autoStretchBwd_def, nonautTangentMap_def, autoTangentMap_def, hfun]
  have hsplit : ∀ s, splitProduct Φ z t₀ s τ = autoSplitProduct φ z s τ := fun s ↦ by
    rw [splitProduct_def, autoSplitProduct_def, hbwd, hfwd]
  rw [lagrangianBetweenness_def, autoLagrangianBetweenness_def]
  simp_rw [hsplit]

theorem autoLagrangianBetweenness_nonneg (φ : ℝ → E → E) (z : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ autoLagrangianBetweenness φ z τ := by
  rw [autoLagrangianBetweenness_def]
  refine mul_nonneg (inv_nonneg.mpr hτ) ?_
  exact intervalIntegral.integral_nonneg hτ fun s _ ↦ autoSplitProduct_nonneg φ z s τ

end Definitions

/-! ### Coordinate Changes and Norm Dependence -/

section CoordinateChange

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Chain rule for a conjugated evolution map `ψ ∘ φ t ∘ ψ⁻¹` near `y = ψ z`:
`D(ψ ∘ φ t ∘ ψ⁻¹)(y) = Dψ(φ t z) ∘ D(φ t)(z) ∘ D(ψ⁻¹)(y)`. -/
theorem fderiv_conjMap {φ : ℝ → E → E} {ψ : E → F} {ψ_inv : F → E} {t : ℝ} {z : E}
    (hψ_diff : DifferentiableAt ℝ ψ (φ t z))
    (hφ_diff : DifferentiableAt ℝ (φ t) z)
    (hψinv_diff : DifferentiableAt ℝ ψ_inv (ψ z))
    (hinv : ψ_inv (ψ z) = z) :
    fderiv ℝ (fun y ↦ ψ (φ t (ψ_inv y))) (ψ z) =
      (fderiv ℝ ψ (φ t z)).comp ((fderiv ℝ (φ t) z).comp (fderiv ℝ ψ_inv (ψ z))) := by
  have hφ' : HasFDerivAt (φ t) (fderiv ℝ (φ t) z) (ψ_inv (ψ z)) := by
    rw [hinv]; exact hφ_diff.hasFDerivAt
  have h1 : HasFDerivAt (fun y ↦ φ t (ψ_inv y))
      ((fderiv ℝ (φ t) z).comp (fderiv ℝ ψ_inv (ψ z))) (ψ z) :=
    hφ'.comp (ψ z) hψinv_diff.hasFDerivAt
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ (φ t z)) (φ t (ψ_inv (ψ z))) := by
    rw [hinv]; exact hψ_diff.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ ψ (φ t (ψ_inv y)))
      ((fderiv ℝ ψ (φ t z)).comp ((fderiv ℝ (φ t) z).comp (fderiv ℝ ψ_inv (ψ z)))) (ψ z) :=
    hψ'.comp (ψ z) h1
  exact h2.fderiv

/-- When `ψ` and `ψ_inv` are local inverse maps at `z` and `ψ z`, `D(ψ⁻¹)(ψ z)` is the
continuous linear inverse of `Dψ(z)`. -/
theorem fderiv_localInverse_comp {ψ : E → F} {ψ_inv : F → E} {z : E}
    (hψ_diff : DifferentiableAt ℝ ψ z) (hψinv_diff : DifferentiableAt ℝ ψ_inv (ψ z))
    (hleft : ψ_inv ∘ ψ =ᶠ[𝓝 z] id) (hright : ψ ∘ ψ_inv =ᶠ[𝓝 (ψ z)] id) :
    (fderiv ℝ ψ_inv (ψ z)).comp (fderiv ℝ ψ z) = ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ ψ z).comp (fderiv ℝ ψ_inv (ψ z)) = ContinuousLinearMap.id ℝ F := by
  have hz : ψ_inv (ψ z) = z := by simpa using hleft.eq_of_nhds
  have hl : HasFDerivAt (ψ_inv ∘ ψ) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).congr_of_eventuallyEq hleft
  have hl' : HasFDerivAt (ψ_inv ∘ ψ)
      ((fderiv ℝ ψ_inv (ψ z)).comp (fderiv ℝ ψ z)) z :=
    hψinv_diff.hasFDerivAt.comp z hψ_diff.hasFDerivAt
  have hr : HasFDerivAt (ψ ∘ ψ_inv) (ContinuousLinearMap.id ℝ F) (ψ z) :=
    (hasFDerivAt_id (ψ z)).congr_of_eventuallyEq hright
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ z) (ψ_inv (ψ z)) := by
    rw [hz]; exact hψ_diff.hasFDerivAt
  have hr' : HasFDerivAt (ψ ∘ ψ_inv)
      ((fderiv ℝ ψ z).comp (fderiv ℝ ψ_inv (ψ z))) (ψ z) :=
    hψ'.comp (ψ z) hψinv_diff.hasFDerivAt
  exact ⟨(hl'.unique hl), (hr'.unique hr)⟩

/-- Conjugating a map family by a linear isometry equivalence `U : E ≃ₗᵢ[ℝ] F` preserves
`autoTangentMap`'s `sigmaMax`, and hence preserves autonomous Lagrangian betweenness. -/
theorem autoLagrangianBetweenness_conj_isometry (U : E ≃ₗᵢ[ℝ] F) (φ : ℝ → E → E)
    (z : E) (τ : ℝ) :
    autoLagrangianBetweenness (fun t y ↦ U (φ t (U.symm y))) (U z) τ =
      autoLagrangianBetweenness φ z τ := by
  have hderiv (t : ℝ) :
      sigmaMax (autoTangentMap (fun s y ↦ U (φ s (U.symm y))) t (U z)) =
        sigmaMax (autoTangentMap φ t z) := by
    rw [autoTangentMap_def, autoTangentMap_def]
    by_cases hφ : DifferentiableAt ℝ (φ t) z
    · have hU := U.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt
        (x := φ t z)
      have hUsym := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt
        (x := U z)
      have hfd := fderiv_conjMap (ψ := (U : E → F)) (ψ_inv := (U.symm : F → E)) hU hφ hUsym
        (U.symm_apply_apply z)
      have hU_fd : fderiv ℝ (U : E → F) (φ t z) = (U : E →L[ℝ] F) :=
        U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
      have hUsym_fd : fderiv ℝ (U.symm : F → E) (U z) = (U.symm : F →L[ℝ] E) :=
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
      rw [hfd, hU_fd, hUsym_fd]
      exact sigmaMax_conj_isometry U U (fderiv ℝ (φ t) z)
    · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ U (φ t (U.symm y))) (U z) := by
        intro hdiff
        have hcomp : DifferentiableAt ℝ (fun x ↦ U.symm (U (φ t (U.symm (U x))))) z :=
          (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt).comp z
            (hdiff.comp z (U.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt))
        have heq : (fun x ↦ U.symm (U (φ t (U.symm (U x))))) = φ t := by
          ext x; simp
        rw [heq] at hcomp
        exact hφ hcomp
      rw [fderiv_zero_of_not_differentiableAt hφ, fderiv_zero_of_not_differentiableAt hnot,
        sigmaMax_zero, sigmaMax_zero]
  rw [autoLagrangianBetweenness_def, autoLagrangianBetweenness_def]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [autoSplitProduct_def, autoSplitProduct_def, autoStretchBwd_def, autoStretchBwd_def,
    autoStretchFwd_def, autoStretchFwd_def, hderiv (-s), hderiv (τ - s)]

/-- **Symplectic transformations need not preserve `sigmaMax`**: the hyperbolic rescaling
`S = diag(2, 1/2)` lies in `Matrix.symplecticGroup (Fin 1) ℝ`, yet conjugating the
shear matrix `M = [[1, 1], [0, 1]]` by `S` strictly increases `sigmaMax`. -/
theorem exists_symplectic_not_preserving_sigmaMax :
    let S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 ((2 : ℝ)⁻¹ • 1)
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks 1 1 0 1
    S ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧
      sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) (S * M * S⁻¹)) ≠
        sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
  dsimp only
  set S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 ((2 : ℝ)⁻¹ • 1)
  set Sinv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 ((2 : ℝ) • 1)
  set M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks 1 1 0 1
  have hS_symp : S ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, by simp, ?_⟩
    ext i j
    simp [smul_smul]
  have hSSinv : S * Sinv = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [S, Sinv, Matrix.mul_apply, Fintype.sum_sum_type]
  have hinv_eq : S⁻¹ = Sinv := Matrix.inv_eq_right_inv hSSinv
  have hconj :
      S * M * S⁻¹ = Matrix.fromBlocks 1 ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1 := by
    rw [hinv_eq]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [S, Sinv, M, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num
  have hne : sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) (S * M * S⁻¹)) ≠
      sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
    rw [hconj]
    set T₁ := Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
        ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1)
    set T₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) M
    let e₁ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := EuclideanSpace.single (Sum.inr 0) 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
    have hT₁_ge : 4 ≤ sigmaMax T₁ := by
      have hle := norm_apply_le_sigmaMax_mul T₁ e₁
      rw [he₁, mul_one] at hle
      have h4 : (T₁ e₁).ofLp (Sum.inl 0) = 4 := by
        change ((Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) ((4 : ℝ) • 1) 0 1) *ᵥ
          e₁.ofLp) (Sum.inl 0) = 4
        simp [e₁, Matrix.mulVec, dotProduct]
      have hcoord : 4 ≤ ‖T₁ e₁‖ := by
        calc (4 : ℝ) = ‖(T₁ e₁).ofLp (Sum.inl 0)‖ := by rw [h4]; norm_num
          _ ≤ ‖T₁ e₁‖ := PiLp.norm_apply_le (T₁ e₁) (Sum.inl 0)
      exact hcoord.trans hle
    have hT₂_le : sigmaMax T₂ ≤ 2 := by
      refine (sigmaMax_le_iff (by norm_num)).mpr fun v ↦ ?_
      have hsq : ‖T₂ v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
        have hv : ‖v‖ ^ 2 = (v.ofLp (Sum.inl 0)) ^ 2 + (v.ofLp (Sum.inr 0)) ^ 2 := by
          simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        have hc0 : (T₂ v).ofLp (Sum.inl 0) = v.ofLp (Sum.inl 0) + v.ofLp (Sum.inr 0) := by
          change ((Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1) *ᵥ v.ofLp)
            (Sum.inl 0) = v.ofLp (Sum.inl 0) + v.ofLp (Sum.inr 0)
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        have hc1 : (T₂ v).ofLp (Sum.inr 0) = v.ofLp (Sum.inr 0) := by
          change ((Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1) *ᵥ v.ofLp)
            (Sum.inr 0) = v.ofLp (Sum.inr 0)
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        have hTv : ‖T₂ v‖ ^ 2 =
            (v.ofLp (Sum.inl 0) + v.ofLp (Sum.inr 0)) ^ 2 + (v.ofLp (Sum.inr 0)) ^ 2 := by
          simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hc0, hc1]
        rw [hTv, mul_pow, hv]
        nlinarith [sq_nonneg (v.ofLp (Sum.inl 0) - v.ofLp (Sum.inr 0))]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    linarith
  exact ⟨hS_symp, hne⟩

end CoordinateChange

end Papers.arxiv_2609_14378
