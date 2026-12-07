module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Humpherys, "Riccati Stability
   Without Auxiliary Matrices", arXiv:2609.06275, https://arxiv.org/abs/2609.06275v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_06275.CovarianceRadius

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Complex.Conjugation

/-!
# Ellipsoidal Norm Duality for the Covariance Radius

This module defines the ellipsoidal conjugation
`ellipsoidalConj H X = CFC.sqrt H * X * (CFC.sqrt H)⁻¹`, characterizes `‖H^{1/2} X H^{-1/2}‖ ≤ γ`
in Loewner order, proves `covRadius S = inf_{H > 0} sup_{X ∈ S} ‖H^{1/2} X H^{-1/2}‖` via
Hahn–Banach separation and Carathéodory extraction in the `n ^ 2`-dimensional space of
Hermitian matrices, and deduces the single-matrix reduction
`covRadius {0, X} = (spectralRadius ℂ X).toReal`.

## Main declarations

- `Papers.arxiv_2609_06275.ellipsoidalConj`, `ellipsoidalConj_def`, `ellipsoidalConj_zero`,
  `ellipsoidalConj_smul`, `ellipsoidalConj_one_left`, `ellipsoidalConj_one_of_posDef`,
  `ellipsoidalConj_mul_of_posDef`, `ellipsoidalConj_pow_of_posDef`.
- `Papers.arxiv_2609_06275.l2_opNorm_le_iff_posSemidef`,
  `norm_ellipsoidalConj_le_iff_of_posDef`, `le_sq_of_posSemidef_sum_cov_sub_of_posDef`,
  `bddAbove_ellipsoidalNorm_image`, `sSup_ellipsoidalNorm_nonneg`.
- `Papers.arxiv_2609_06275.covRadius_eq_sInf_sSup_ellipsoidalNorm` (`thm:covdual`).
- `Papers.arxiv_2609_06275.sInf_ellipsoidalNorm_eq_spectralRadius`,
  `covRadius_pair_zero_eq_spectralRadius` (`rem:single`).

## Source correspondence

`arXiv:2609.06275v2`, Section 2 (lines 134–189 of `Riccati_final.tex`):
- `\label{thm:covdual}`, `\label{eq:covdual}` (lines 134–176): `ellipsoidalConj`,
  `norm_ellipsoidalConj_le_iff_of_posDef`, `covRadius_eq_sInf_sSup_ellipsoidalNorm`.
- `\label{rem:single}` (lines 180–189): `sInf_ellipsoidalNorm_eq_spectralRadius`,
  `covRadius_pair_zero_eq_spectralRadius`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2609_06275

private lemma toLp_ne_zero {n : Type*} {z : n → ℂ} (hz : z ≠ 0) :
    (WithLp.toLp 2 z : EuclideanSpace ℂ n) ≠ 0 :=
  fun h ↦ hz (congrArg WithLp.ofLp h)

private lemma inv_norm_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
    inv_mul_cancel₀ hv_pos.ne']

private lemma star_dotProduct_conjTranspose_mul_mul {n : Type*} [Fintype n]
    (H X : Matrix n n ℂ) (z : n → ℂ) :
    star z ⬝ᵥ ((Xᴴ * H * X) *ᵥ z) = star (X *ᵥ z) ⬝ᵥ (H *ᵥ (X *ᵥ z)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star]

section EllipsoidalDuality

private lemma exists_isHermitian_re_trace_eq {n : Type*} [Fintype n]
    (φ : selfAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] ℝ) :
    ∃ H : Matrix n n ℂ, H.IsHermitian ∧
      ∀ A : selfAdjoint.submodule ℝ (Matrix n n ℂ), φ A = ((H * A.1).trace).re := by
  classical
  let sym : Matrix n n ℂ →ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix n n ℂ) :=
    { toFun := fun M ↦ ⟨(2⁻¹ : ℝ) • (M + Mᴴ), by
        change IsSelfAdjoint ((2⁻¹ : ℝ) • (M + Mᴴ))
        rw [IsSelfAdjoint, star_smul, star_trivial, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]⟩
      map_add' := fun M N ↦ Subtype.ext (by
        simp [Matrix.conjTranspose_add, smul_add, add_add_add_comm])
      map_smul' := fun r M ↦ Subtype.ext (by
        ext i j; simp [Matrix.smul_apply, Complex.real_smul, mul_left_comm]) }
  let g : Matrix n n ℂ →ₗ[ℝ] ℝ := φ.comp sym
  have hg_conj : ∀ M : Matrix n n ℂ, g Mᴴ = g M := fun M ↦
    congrArg φ (Subtype.ext (by simp [sym, add_comm]))
  have hg_self : ∀ A : selfAdjoint.submodule ℝ (Matrix n n ℂ), g A.1 = φ A := fun A ↦ by
    have hA : A.1ᴴ = A.1 := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
    exact congrArg φ (Subtype.ext (by
      change (2⁻¹ : ℝ) • (A.1 + A.1ᴴ) = A.1; rw [hA, ← two_smul ℝ A.1, smul_smul]; norm_num))
  let H : Matrix n n ℂ := Matrix.of fun j i ↦
    (g (Matrix.single i j (1 : ℂ)) : ℂ) - Complex.I * (g (Matrix.single i j Complex.I) : ℂ)
  refine ⟨H, ?_, fun A ↦ ?_⟩
  · ext j i
    have h1 : (Matrix.single j i (1 : ℂ))ᴴ = Matrix.single i j (1 : ℂ) := by
      ext r s; simp [Matrix.single, Matrix.conjTranspose_apply, and_comm]
    have hI : (Matrix.single j i Complex.I)ᴴ = -Matrix.single i j Complex.I := by
      ext r s
      by_cases h : j = s ∧ i = r <;> simp [Matrix.single, Matrix.conjTranspose_apply, h, and_comm]
    have hg1 : g (Matrix.single i j (1 : ℂ)) = g (Matrix.single j i (1 : ℂ)) := by
      rw [← h1, hg_conj]
    have hgI : g (Matrix.single i j Complex.I) = -g (Matrix.single j i Complex.I) := by
      have := hg_conj (Matrix.single j i Complex.I); rw [hI, map_neg] at this; linarith
    simp [H, Matrix.conjTranspose_apply, hg1, hgI, sub_eq_add_neg]
  · rw [← hg_self A]
    have hdecomp : A.1 = ∑ i : n, ∑ j : n,
        ((A.1 i j).re • Matrix.single i j (1 : ℂ) +
          (A.1 i j).im • Matrix.single i j Complex.I) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
        Complex.real_smul]
      rw [Finset.sum_eq_single r (fun i _ hir ↦ by
          exact Finset.sum_eq_zero fun j _ ↦ by simp [hir]) (by simp),
        Finset.sum_eq_single s (fun j _ hjs ↦ by simp [hjs]) (by simp)]
      simp [Complex.re_add_im]
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_add, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Complex.re_sum, H, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [Complex.mul_re]; ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Similarity conjugation `H^{1/2} X H^{-1/2} = CFC.sqrt H * X * (CFC.sqrt H)⁻¹`. -/
noncomputable def ellipsoidalConj (H X : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt H * X * (CFC.sqrt H)⁻¹

/-- Definitional unfolding of `ellipsoidalConj`. -/
theorem ellipsoidalConj_def (H X : Matrix n n ℂ) :
    ellipsoidalConj H X = CFC.sqrt H * X * (CFC.sqrt H)⁻¹ := by
  rfl

@[simp, grind =]
theorem ellipsoidalConj_zero (H : Matrix n n ℂ) : ellipsoidalConj H 0 = 0 := by
  simp [ellipsoidalConj_def]

@[simp, grind =]
theorem ellipsoidalConj_smul (H : Matrix n n ℂ) (c : ℂ) (X : Matrix n n ℂ) :
    ellipsoidalConj H (c • X) = c • ellipsoidalConj H X := by
  simp [ellipsoidalConj_def]

@[simp, grind =]
theorem ellipsoidalConj_one_left (X : Matrix n n ℂ) : ellipsoidalConj 1 X = X := by
  simp [ellipsoidalConj_def, CFC.sqrt_one]

@[simp, grind =]
theorem ellipsoidalConj_one_of_posDef {H : Matrix n n ℂ} (hH : H.PosDef) :
    ellipsoidalConj H 1 = 1 := by
  have hunit : IsUnit (CFC.sqrt H) := hH.isStrictlyPositive.isUnit_cfcSqrt H
  rw [ellipsoidalConj_def, Matrix.mul_one,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

/-- Multiplicativity of `ellipsoidalConj H` for positive-definite `H`. -/
theorem ellipsoidalConj_mul_of_posDef {H : Matrix n n ℂ} (hH : H.PosDef) (X Y : Matrix n n ℂ) :
    ellipsoidalConj H (X * Y) = ellipsoidalConj H X * ellipsoidalConj H Y := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hH.isStrictlyPositive.isUnit_cfcSqrt H)
  simp only [ellipsoidalConj_def, Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (CFC.sqrt H)⁻¹, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Power compatibility of `ellipsoidalConj H` for positive-definite `H`. -/
theorem ellipsoidalConj_pow_of_posDef {H : Matrix n n ℂ} (hH : H.PosDef) (X : Matrix n n ℂ) :
    ∀ k : ℕ, ellipsoidalConj H (X ^ k) = ellipsoidalConj H X ^ k
  | 0 => by simp [ellipsoidalConj_one_of_posDef hH]
  | k + 1 => by
      rw [pow_succ, ellipsoidalConj_mul_of_posDef hH, ellipsoidalConj_pow_of_posDef hH X k,
        pow_succ]

/-- Operator-norm bound `‖M‖ ≤ γ` iff `(γ ^ 2 : ℝ) • 1 - Mᴴ * M` is positive semidefinite
(`0 ≤ γ`). -/
theorem l2_opNorm_le_iff_posSemidef (M : Matrix n n ℂ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ‖M‖ ≤ γ ↔ ((γ ^ 2 : ℝ) • (1 : Matrix n n ℂ) - Mᴴ * M).PosSemidef := by
  set D : Matrix n n ℂ := (γ ^ 2 : ℝ) • (1 : Matrix n n ℂ) - Mᴴ * M
  have hDherm : D.IsHermitian :=
    (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (Matrix.isHermitian_conjTranspose_mul_self M)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hDherm,
    ← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff hγ]
  have hquad : ∀ z : n → ℂ, star z ⬝ᵥ (D *ᵥ z) =
      (((γ * ‖WithLp.toLp 2 z‖) ^ 2 -
        ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M (WithLp.toLp 2 z)‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    have hnorm_sq : ∀ v : n → ℂ, star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := fun v ↦ by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : star z ⬝ᵥ (((γ ^ 2 : ℝ) • (1 : Matrix n n ℂ)) *ᵥ z) =
        (((γ * ‖WithLp.toLp 2 z‖) ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul, hnorm_sq z]
      push_cast; ring
    have h2 : star z ⬝ᵥ ((Mᴴ * M) *ᵥ z) =
        ((‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M (WithLp.toLp 2 z)‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Matrix.mul_one] using
        (star_dotProduct_conjTranspose_mul_mul 1 M z).trans
          (by rw [Matrix.one_mulVec, hnorm_sq (M *ᵥ z)]; rfl)
    rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, Complex.ofReal_sub]
  constructor
  · intro hle z
    rw [hquad z, RCLike.nonneg_iff]
    exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hle (WithLp.toLp 2 z)) 2),
      RCLike.ofReal_im _⟩
  · intro hnonneg x
    have hx : 0 ≤ (star x.ofLp ⬝ᵥ (D *ᵥ x.ofLp)).re :=
      (RCLike.nonneg_iff.mp (hnonneg x.ofLp)).1
    rw [hquad x.ofLp, Complex.ofReal_re, sub_nonneg] at hx
    exact le_of_sq_le_sq hx (mul_nonneg hγ (norm_nonneg x))

/-- **Loewner order characterization of the ellipsoidal operator norm**: for positive-definite `H`
and `0 ≤ γ`, `‖H^{1/2} X H^{-1/2}‖ ≤ γ` iff `(γ ^ 2 : ℝ) • H - Xᴴ * H * X` is positive
semidefinite. -/
theorem norm_ellipsoidalConj_le_iff_of_posDef {H : Matrix n n ℂ} (hH : H.PosDef) (X : Matrix n n ℂ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ‖ellipsoidalConj H X‖ ≤ γ ↔ ((γ ^ 2 : ℝ) • H - Xᴴ * H * X).PosSemidef := by
  have hRherm : (CFC.sqrt H)ᴴ = CFC.sqrt H :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have hRsq : CFC.sqrt H * CFC.sqrt H = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hRdet : IsUnit (CFC.sqrt H).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hH.isStrictlyPositive.isUnit_cfcSqrt H)
  have hRinvherm : ((CFC.sqrt H)⁻¹)ᴴ = (CFC.sqrt H)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hRherm]
  have hcong : (γ ^ 2 : ℝ) • (1 : Matrix n n ℂ) - (ellipsoidalConj H X)ᴴ * ellipsoidalConj H X =
      ((CFC.sqrt H)⁻¹)ᴴ * ((γ ^ 2 : ℝ) • H - Xᴴ * H * X) * (CFC.sqrt H)⁻¹ := by
    have h1 : (CFC.sqrt H)⁻¹ * H * (CFC.sqrt H)⁻¹ = 1 := by
      calc (CFC.sqrt H)⁻¹ * H * (CFC.sqrt H)⁻¹
          = ((CFC.sqrt H)⁻¹ * CFC.sqrt H) * (CFC.sqrt H * (CFC.sqrt H)⁻¹) := by
            nth_rw 2 [← hRsq]; simp [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ hRdet, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul]
    have h2 : (ellipsoidalConj H X)ᴴ * ellipsoidalConj H X =
        (CFC.sqrt H)⁻¹ * (Xᴴ * H * X) * (CFC.sqrt H)⁻¹ := by
      rw [ellipsoidalConj_def]
      simp only [Matrix.conjTranspose_mul, hRherm, hRinvherm, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt H) (CFC.sqrt H), hRsq]
    rw [hRinvherm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2]
  rw [l2_opNorm_le_iff_posSemidef _ hγ, hcong]
  refine ⟨fun hpsd ↦ ?_, fun hpsd ↦ hpsd.conjTranspose_mul_mul_same (CFC.sqrt H)⁻¹⟩
  have hback := hpsd.conjTranspose_mul_mul_same (CFC.sqrt H)ᴴ
  rw [Matrix.conjTranspose_conjTranspose, hRherm] at hback
  simpa only [hRinvherm, ← Matrix.mul_assoc, Matrix.mul_assoc _ (CFC.sqrt H)⁻¹ (CFC.sqrt H),
    Matrix.mul_nonsing_inv _ hRdet, Matrix.nonsing_inv_mul _ hRdet, Matrix.one_mul,
    Matrix.mul_one] using hback

/-- Pairing any finite covariance balance `∑ j, X_j z_j z_jᴴ X_jᴴ ≽ t ∑ j, z_j z_jᴴ` against a
positive-definite `H` with `∀ j, ‖H^{1/2} X_j H^{-1/2}‖ ≤ γ` yields `t ≤ γ ^ 2`. -/
theorem le_sq_of_posSemidef_sum_cov_sub_of_posDef {H : Matrix n n ℂ} (hH : H.PosDef) {m : ℕ}
    {X : Fin m → Matrix n n ℂ} {z : Fin m → n → ℂ} {t γ : ℝ} (hγ : 0 ≤ γ)
    (hXγ : ∀ j, ‖ellipsoidalConj H (X j)‖ ≤ γ) (hz : ∃ j, z j ≠ 0)
    (hbal : (∑ j, X j * rankOneCov (z j) * (X j)ᴴ - (t : ℂ) • ∑ j, rankOneCov (z j)).PosSemidef) :
    t ≤ γ ^ 2 := by
  have htr : 0 ≤ ((H * (∑ j, X j * rankOneCov (z j) * (X j)ᴴ -
      (t : ℂ) • ∑ j, rankOneCov (z j))).trace).re :=
    hH.posSemidef.re_trace_mul_nonneg hbal
  simp only [mul_rankOneCov_conjTranspose, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, Complex.sub_re, Complex.re_sum,
    smul_eq_mul, Complex.re_ofReal_mul, re_trace_mul_rankOneCov] at htr
  have hsum_le : ∑ j : Fin m, (star (X j *ᵥ z j) ⬝ᵥ (H *ᵥ (X j *ᵥ z j))).re ≤
      γ ^ 2 * ∑ j : Fin m, (star (z j) ⬝ᵥ (H *ᵥ z j)).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpsd_j := (norm_ellipsoidalConj_le_iff_of_posDef hH (X j) hγ).mp (hXγ j)
    have hq : 0 ≤ (star (z j) ⬝ᵥ ((((γ ^ 2 : ℝ) • H - (X j)ᴴ * H * X j)) *ᵥ z j)).re :=
      (RCLike.nonneg_iff.mp (hpsd_j.dotProduct_mulVec_nonneg (z j))).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul,
      star_dotProduct_conjTranspose_mul_mul, Complex.sub_re, Complex.re_ofReal_mul] at hq
    linarith
  obtain ⟨j₀, hj₀⟩ := hz
  have hsum_pos : 0 < ∑ j : Fin m, (star (z j) ⬝ᵥ (H *ᵥ z j)).re :=
    (hH.re_dotProduct_pos hj₀).trans_le (Finset.single_le_sum
      (f := fun j : Fin m ↦ (star (z j) ⬝ᵥ (H *ᵥ z j)).re)
      (fun j _ ↦ (RCLike.nonneg_iff.mp (hH.posSemidef.dotProduct_mulVec_nonneg (z j))).1)
      (Finset.mem_univ j₀))
  exact le_of_mul_le_mul_right (by linarith) hsum_pos

/-- For compact `S`, the image of `X ↦ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖` on `S` is bounded
above. -/
theorem bddAbove_ellipsoidalNorm_image {S : Set (Matrix n n ℂ)} (hK : IsCompact S)
    (H : Matrix n n ℂ) :
    BddAbove ((fun X : Matrix n n ℂ ↦ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖) '' S) :=
  (hK.image (by fun_prop)).bddAbove

/-- For compact `S` containing `0`, the supremum of `‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖` over
`X ∈ S` is nonnegative. -/
theorem sSup_ellipsoidalNorm_nonneg {S : Set (Matrix n n ℂ)} (hK : IsCompact S)
    (h0 : (0 : Matrix n n ℂ) ∈ S) (H : Matrix n n ℂ) :
    0 ≤ sSup ((fun X : Matrix n n ℂ ↦ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖) '' S) :=
  le_csSup_of_le (bddAbove_ellipsoidalNorm_image hK H) ⟨0, h0, rfl⟩ (by simp)

/-- Hahn–Banach separation and Carathéodory extraction: if `0 < t` and no positive-definite `H`
contracts `S` strictly below `√t`, then `t ∈ covBalanceSet S`. -/
private lemma mem_covBalanceSet_of_forall_posDef_not_lt [Nonempty n] {S : Set (Matrix n n ℂ)}
    (hK : IsCompact S) (h0 : (0 : Matrix n n ℂ) ∈ S) {t : ℝ} (ht_pos : 0 < t)
    (hno : ∀ H : Matrix n n ℂ, H.PosDef →
      ¬ (∃ r : ℝ, r < Real.sqrt t ∧
        ∀ X ∈ S, ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖ ≤ r)) :
    t ∈ covBalanceSet S := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let E := selfAdjoint.submodule ℝ (Matrix n n ℂ)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hK
  let Sph := Metric.sphere (0 : EuclideanSpace ℂ n) 1
  let _ : CompactSpace Sph := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let Φ : S × Sph → E := fun p ↦
    ⟨t • rankOneCov p.2.1.ofLp - p.1.1 * rankOneCov p.2.1.ofLp * (p.1.1)ᴴ, by
      change IsSelfAdjoint _
      rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_smul, star_trivial, mul_rankOneCov_conjTranspose,
        conjTranspose_rankOneCov, conjTranspose_rankOneCov]⟩
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _
    have hv : Continuous (fun p : S × Sph ↦ p.2.1.ofLp) :=
      (PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd)
    have hcov : Continuous (fun p : S × Sph ↦ rankOneCov p.2.1.ofLp) :=
      continuous_matrix fun i j ↦ by
        simp only [rankOneCov_apply]
        have hi := (continuous_apply i).comp hv
        have hj := (continuous_apply j).comp hv
        fun_prop
    have hX : Continuous (fun p : S × Sph ↦ p.1.1) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const (y := t)).smul hcov).sub ((hX.mul hcov).mul hX.matrix_conjTranspose)
  let Ct : Set E := Set.range Φ
  have hConv_compact : IsCompact (convexHull ℝ Ct) := (isCompact_range hΦ_cont).convexHull
  have h0_mem : (0 : E) ∈ convexHull ℝ Ct := by
    by_contra h0_not
    obtain ⟨f, ε, hf0, hf_sep⟩ := _root_.geometric_hahn_banach_point_closed
      (convex_convexHull ℝ Ct) hConv_compact.isClosed h0_not
    have hε_pos : 0 < ε := by simpa only [map_zero] using hf0
    obtain ⟨H, hH_herm, hH_rep⟩ := exists_isHermitian_re_trace_eq f.toLinearMap
    have hineq : ∀ X ∈ S, ∀ u ∈ Sph, ε ≤ t * (star u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)).re -
        (star (X *ᵥ u.ofLp) ⬝ᵥ (H *ᵥ (X *ᵥ u.ofLp))).re := fun X hXS u hu ↦ by
      have hlt := (hf_sep _ (subset_convexHull ℝ Ct ⟨(⟨X, hXS⟩, ⟨u, hu⟩), rfl⟩)).le
      change ε ≤ f.toLinearMap (Φ (⟨X, hXS⟩, ⟨u, hu⟩)) at hlt
      rw [hH_rep] at hlt
      simpa only [Φ, mul_rankOneCov_conjTranspose, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.real_smul,
        Complex.re_ofReal_mul, re_trace_mul_rankOneCov] using hlt
    have hH_posDef : H.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hH_herm fun z hz ↦ by
      have hz_ne := toLp_ne_zero hz
      have hz_pos : 0 < ‖WithLp.toLp 2 z‖ := norm_pos_iff.mpr hz_ne
      let u := ‖WithLp.toLp 2 z‖⁻¹ • WithLp.toLp 2 z
      have h0i := hineq 0 h0 u (inv_norm_smul_mem_sphere hz_ne)
      simp only [Matrix.zero_mulVec, star_zero, zero_dotProduct, Complex.zero_re, sub_zero] at h0i
      have hu_pos : 0 < (star u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)).re :=
        pos_of_mul_pos_right (hε_pos.trans_le h0i) ht_pos.le
      change 0 < (star (‖WithLp.toLp 2 z‖⁻¹ • z) ⬝ᵥ
        (H *ᵥ (‖WithLp.toLp 2 z‖⁻¹ • z))).re at hu_pos
      rw [star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul] at hu_pos
      exact RCLike.pos_iff.mpr ⟨(mul_pos_iff_of_pos_left (inv_pos.mpr hz_pos)).mp
        ((mul_pos_iff_of_pos_left (inv_pos.mpr hz_pos)).mp hu_pos),
        hH_herm.im_star_dotProduct_mulVec_self z⟩
    have hub : ∀ u ∈ Sph, (star u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)).re ≤ ‖H‖ := fun u hu ↦ by
      have hinner :
          ⟪u, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H u⟫_ℂ = star u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      calc (star u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)).re
          ≤ ‖⟪u, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H u⟫_ℂ‖ := hinner ▸ Complex.re_le_norm _
        _ ≤ ‖u‖ * (‖H‖ * ‖u‖) := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            (by
              rw [← Matrix.l2_opNorm_toEuclideanCLM]
              exact (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H).le_opNorm u)
            (norm_nonneg u))
        _ = ‖H‖ := by rw [mem_sphere_zero_iff_norm.mp hu, one_mul, mul_one]
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have he₀ : (EuclideanSpace.single i₀ 1 : EuclideanSpace ℂ n) ∈ Sph := by simp [Sph]
    have hH_norm_pos : 0 < ‖H‖ := by
      have h0i := hineq 0 h0 _ he₀
      simp only [Matrix.zero_mulVec, star_zero, zero_dotProduct, Complex.zero_re, sub_zero] at h0i
      exact (pos_of_mul_pos_right (hε_pos.trans_le h0i) ht_pos.le).trans_le (hub _ he₀)
    set δ : ℝ := min (t / 2) (ε / ‖H‖) with hδ_def
    have hδ_pos : 0 < δ := lt_min (half_pos ht_pos) (div_pos hε_pos hH_norm_pos)
    have htδ_pos : 0 < t - δ := by linarith [min_le_left (t / 2) (ε / ‖H‖)]
    refine hno H hH_posDef ⟨Real.sqrt (t - δ), Real.sqrt_lt_sqrt htδ_pos.le (by linarith), ?_⟩
    intro X hXS
    rw [← ellipsoidalConj_def,
      norm_ellipsoidalConj_le_iff_of_posDef hH_posDef X (Real.sqrt_nonneg _),
      Real.sq_sqrt htδ_pos.le, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hQherm : ((t - δ : ℝ) • H - Xᴴ * H * X).IsHermitian :=
      (hH_herm.smul (by simp [IsSelfAdjoint])).sub
        (Matrix.isHermitian_conjTranspose_mul_mul X hH_herm)
    refine ⟨hQherm, fun z ↦ ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · have hz_ne := toLp_ne_zero hz
      have hz_pos : 0 < ‖WithLp.toLp 2 z‖ := norm_pos_iff.mpr hz_ne
      let u := ‖WithLp.toLp 2 z‖⁻¹ • WithLp.toLp 2 z
      have hu := inv_norm_smul_mem_sphere hz_ne
      have h1 := hineq X hXS u hu
      have h2 : δ * (star u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)).re ≤ ε :=
        (mul_le_mul (min_le_right _ _) (hub u hu)
          (RCLike.nonneg_iff.mp (hH_posDef.posSemidef.dotProduct_mulVec_nonneg _)).1
          (div_pos hε_pos hH_norm_pos).le).trans_eq (div_mul_cancel₀ ε hH_norm_pos.ne')
      have hu_re : 0 ≤ (star u.ofLp ⬝ᵥ (((t - δ : ℝ) • H - Xᴴ * H * X) *ᵥ u.ofLp)).re := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
          Complex.real_smul, star_dotProduct_conjTranspose_mul_mul, Complex.sub_re,
          Complex.re_ofReal_mul]
        linarith
      have hzu : z = ‖WithLp.toLp 2 z‖ • u.ofLp := by
        change z = ‖WithLp.toLp 2 z‖ • (‖WithLp.toLp 2 z‖⁻¹ • z)
        rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
      refine RCLike.nonneg_iff.mpr ⟨?_, hQherm.im_star_dotProduct_mulVec_self z⟩
      change 0 ≤ (star z ⬝ᵥ (((t - δ : ℝ) • H - Xᴴ * H * X) *ᵥ z)).re
      rw [hzu, star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hu_re)
  obtain ⟨ι, hι_fin, y, a, hy_range, hy_aff, ha_pos, ha_sum, hy_sum⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_mem
  let _ : Fintype ι := hι_fin
  have _ : Nonempty ι := by by_contra h; simp [not_nonempty_iff.mp h] at ha_sum
  have hfinrank : Module.finrank ℝ E = Fintype.card n ^ 2 := by
    rw [TauCeti.finrank_selfAdjoint_submodule, Module.finrank_matrix, Module.finrank_self, mul_one,
      sq]
  let m := Fintype.card ι
  have hm1 : 1 ≤ m := Fintype.card_pos
  have hm2 : m ≤ Fintype.card n ^ 2 + 1 :=
    hy_aff.card_le_finrank_succ.trans (hfinrank ▸ Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  choose p hp using fun j : Fin m ↦ hy_range ⟨e j, rfl⟩
  let z : Fin m → n → ℂ := fun j ↦ Real.sqrt (a (e j)) • (p j).2.1.ofLp
  have hz_ne : ∃ j : Fin m, z j ≠ 0 := ⟨⟨0, hm1⟩, fun h0 ↦ by
    have hu0 : (p ⟨0, hm1⟩).2.1 = 0 := WithLp.ofLp_injective 2
      ((smul_eq_zero.mp h0).resolve_left (Real.sqrt_pos.mpr (ha_pos _)).ne')
    have h1 := mem_sphere_zero_iff_norm.mp (p ⟨0, hm1⟩).2.2
    rw [hu0, norm_zero] at h1; exact zero_ne_one h1⟩
  refine mem_covBalanceSet_iff.mpr
    ⟨ht_pos.le, m, hm1, hm2, fun j ↦ (p j).1.1, z, fun j ↦ (p j).1.2, hz_ne, ?_⟩
  have hval_zero : ∑ j : Fin m, a (e j) • (y (e j)).1 = 0 := by
    have := congrArg Subtype.val hy_sum
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at this
    simp only [SetLike.val_smul] at this
    rwa [← Equiv.sum_comp e] at this
  have hterm : ∀ j : Fin m,
      (p j).1.1 * rankOneCov (z j) * ((p j).1.1)ᴴ - (t : ℂ) • rankOneCov (z j) =
        -(a (e j) • (y (e j)).1) := fun j ↦ by
    have hzc : rankOneCov (z j) = a (e j) • rankOneCov (p j).2.1.ofLp := by
      simp only [z, rankOneCov_real_smul, Real.sq_sqrt (ha_pos (e j)).le]
    have hpj : (y (e j)).1 = t • rankOneCov (p j).2.1.ofLp -
        (p j).1.1 * rankOneCov (p j).2.1.ofLp * ((p j).1.1)ᴴ := congrArg Subtype.val (hp j).symm
    rw [hzc, hpj, Complex.coe_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_comm, neg_sub]
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp only [hterm, Finset.sum_neg_distrib, hval_zero, neg_zero]
  exact Matrix.PosSemidef.zero

/-- **Covariance-ellipsoidal duality**: for every compact set `S` of `n × n` complex matrices
containing `0`, `covRadius S` equals `inf_{H > 0} sup_{X ∈ S} ‖H^{1/2} X H^{-1/2}‖`. -/
theorem covRadius_eq_sInf_sSup_ellipsoidalNorm {S : Set (Matrix n n ℂ)} (hK : IsCompact S)
    (h0 : (0 : Matrix n n ℂ) ∈ S) :
    covRadius S =
      sInf ((fun H : Matrix n n ℂ ↦
        sSup ((fun X : Matrix n n ℂ ↦ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖) '' S)) ''
        {H : Matrix n n ℂ | H.PosDef}) := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [covRadius_eq_zero_of_isEmpty]
    have h0pos : (0 : Matrix n n ℂ).PosDef :=
      ⟨Matrix.isHermitian_zero, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
    have hval : ∀ H : Matrix n n ℂ,
        sSup ((fun X : Matrix n n ℂ ↦ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖) '' S) = 0 := fun H ↦ by
      have himg : ((fun X : Matrix n n ℂ ↦ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖) '' S) = {0} := by
        ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
        refine ⟨fun ⟨X, _, hr⟩ ↦ ?_, fun hr ↦ ⟨0, h0, by simp [hr]⟩⟩
        rw [← hr, Subsingleton.elim (CFC.sqrt H * X * (CFC.sqrt H)⁻¹) 0, norm_zero]
      rw [himg, csSup_singleton]
    have hset : ((fun H : Matrix n n ℂ ↦
        sSup ((fun X : Matrix n n ℂ ↦ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖) '' S)) ''
        {H : Matrix n n ℂ | H.PosDef}) = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨H, _, hy⟩ ↦ by rw [← hy, hval H], fun hy ↦ ⟨0, h0pos, by rw [hy, hval 0]⟩⟩
    rw [hset, csInf_singleton]
  · set g : Matrix n n ℂ → ℝ := fun H ↦
      sSup ((fun X : Matrix n n ℂ ↦ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖) '' S)
    set α : ℝ := sInf (g '' {H : Matrix n n ℂ | H.PosDef})
    have hPD_ne : (g '' {H : Matrix n n ℂ | H.PosDef}).Nonempty :=
      ⟨g 1, 1, Matrix.PosDef.one, rfl⟩
    have hPD_bdd : BddBelow (g '' {H : Matrix n n ℂ | H.PosDef}) :=
      ⟨0, fun _ ⟨H, _, hr⟩ ↦ hr ▸ sSup_ellipsoidalNorm_nonneg hK h0 H⟩
    have hα_nonneg : 0 ≤ α := le_csInf hPD_ne fun _ ⟨H, _, hr⟩ ↦
      hr ▸ sSup_ellipsoidalNorm_nonneg hK h0 H
    apply le_antisymm
    · refine le_csInf hPD_ne ?_
      rintro _ ⟨H, hH, rfl⟩
      have hg0 := sSup_ellipsoidalNorm_nonneg hK h0 H
      rw [covRadius_def, Real.sqrt_le_iff]
      refine ⟨hg0, csSup_le ⟨0, zero_mem_covBalanceSet ⟨0, h0⟩⟩ fun t ht ↦ ?_⟩
      obtain ⟨_, m, _, _, X, z, hX, hz, hpsd⟩ := mem_covBalanceSet_iff.mp ht
      exact le_sq_of_posSemidef_sum_cov_sub_of_posDef hH hg0
        (fun j ↦ le_csSup (bddAbove_ellipsoidalNorm_image hK H) ⟨X j, hX j, rfl⟩) hz hpsd
    · suffices hsq : α ^ 2 ≤ covRadius S ^ 2 from le_of_sq_le_sq hsq (covRadius_nonneg S)
      rw [covRadius_sq_eq_sSup hK h0]
      by_contra! hlt
      have hsSup0 : 0 ≤ sSup (covBalanceSet S) :=
        le_csSup (bddAbove_covBalanceSet_of_isCompact hK) (zero_mem_covBalanceSet ⟨0, h0⟩)
      set tMid := (sSup (covBalanceSet S) + α ^ 2) / 2 with htMid_def
      have htMid_pos : 0 < tMid := by linarith
      have htMid_lt : tMid < α ^ 2 := by linarith
      have htMid_mem : tMid ∈ covBalanceSet S :=
        mem_covBalanceSet_of_forall_posDef_not_lt hK h0 htMid_pos fun H hH ⟨r, hr_lt, hr_ub⟩ ↦ by
          have hg_le : g H ≤ max r 0 := csSup_le ⟨0, 0, h0, by simp⟩ fun _ ⟨X, hXS, hx⟩ ↦
            hx ▸ (hr_ub X hXS).trans (le_max_left r 0)
          have hα_lt : α < Real.sqrt tMid := (csInf_le hPD_bdd ⟨H, hH, rfl⟩).trans_lt
            (hg_le.trans_lt (max_lt hr_lt (Real.sqrt_pos.mpr htMid_pos)))
          have := pow_lt_pow_left₀ hα_lt hα_nonneg (by decide : 2 ≠ 0)
          rw [Real.sq_sqrt htMid_pos.le] at this
          linarith
      linarith [le_csSup (bddAbove_covBalanceSet_of_isCompact hK) htMid_mem]

end EllipsoidalDuality

section SingleMatrixSpectralRadius

variable {n : Type*} [Fintype n]

/-- **Single-matrix ellipsoidal norm formula**: for every complex `n × n` matrix `X`,
`inf_{H > 0} ‖H^{1/2} X H^{-1/2}‖ = (spectralRadius ℂ X).toReal`. -/
theorem sInf_ellipsoidalNorm_eq_spectralRadius [DecidableEq n] (X : Matrix n n ℂ) :
    sInf ((fun H : Matrix n n ℂ ↦ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖) ''
      {H : Matrix n n ℂ | H.PosDef}) = (spectralRadius ℂ X).toReal := by
  rcases isEmpty_or_nonempty n with _ | _
  · have h0pos : (0 : Matrix n n ℂ).PosDef :=
      ⟨Matrix.isHermitian_zero, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
    have hset : ((fun H : Matrix n n ℂ ↦ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖) ''
        {H : Matrix n n ℂ | H.PosDef}) = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨H, _, hy⟩ ↦ ?_, fun hy ↦ ⟨0, h0pos, ?_⟩⟩
      · rw [← hy, Subsingleton.elim (CFC.sqrt H * X * (CFC.sqrt H)⁻¹) 0, norm_zero]
      · rw [hy, Subsingleton.elim (CFC.sqrt (0 : Matrix n n ℂ) * X * (CFC.sqrt 0)⁻¹) 0, norm_zero]
    rw [hset, csInf_singleton, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]
  · set r := (spectralRadius ℂ X).toReal with hr_def
    set T := (fun H : Matrix n n ℂ ↦ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖) ''
      {H : Matrix n n ℂ | H.PosDef}
    have hT_ne : T.Nonempty := ⟨_, 1, Matrix.PosDef.one, rfl⟩
    have hT_bdd : BddBelow T := ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _⟩
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set γ := r + ε with hγ_def
      set c := r + ε / 2 with hc_def
      have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
      have hc_pos : 0 < c := by linarith
      have hγ_pos : 0 < γ := by linarith
      have hc_lt_γ : c < γ := by linarith
      have hne_top : spectralRadius ℂ X ≠ ⊤ :=
        (spectralRadius_le_nnNorm X).trans_lt ENNReal.coe_lt_top |>.ne
      have hrad_lt : spectralRadius ℂ X < ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_toReal hne_top, ← hr_def]
        exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (by linarith)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius X).eventually_lt_const hrad_lt)
      let Y : Matrix n n ℂ := (γ : ℂ)⁻¹ • X
      set q := (c / γ) ^ 2
      have hq_lt_one : q < 1 := by
        have h1 : c / γ < 1 := (div_lt_one hγ_pos).mpr hc_lt_γ
        have h0 : 0 ≤ c / γ := div_nonneg hc_pos.le hγ_pos.le
        nlinarith
      have hterm_bound : ∀ k : ℕ, N + 1 ≤ k → ‖(Y ^ k)ᴴ * (Y ^ k)‖ ≤ q ^ k := fun k hk ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hrpow_lt : ‖X ^ k‖ ^ (1 / (k : ℝ)) < c :=
          (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp (hN k (by omega))
        have hXpow : ‖X ^ k‖ ≤ c ^ k := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hrpow_lt.le hk_pos.le
          rwa [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one,
            Real.rpow_natCast] at h1
        have hYpow : ‖Y ^ k‖ ≤ (c / γ) ^ k := by
          rw [smul_pow, norm_smul, norm_pow, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hγ_pos.le, div_pow, inv_pow, ← div_eq_inv_mul]
          exact div_le_div_of_nonneg_right hXpow (pow_nonneg hγ_pos.le k)
        calc ‖(Y ^ k)ᴴ * (Y ^ k)‖
            ≤ ‖(Y ^ k)ᴴ‖ * ‖Y ^ k‖ := norm_mul_le _ _
          _ = ‖Y ^ k‖ ^ 2 := by rw [← star_eq_conjTranspose, norm_star, sq]
          _ ≤ ((c / γ) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hYpow 2
          _ = q ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      have hsum_Y : Summable (fun k : ℕ ↦ (Y ^ k)ᴴ * (Y ^ k)) :=
        Summable.of_norm_bounded_eventually_nat
          (summable_geometric_of_lt_one (sq_nonneg _) hq_lt_one)
          (eventually_atTop.mpr ⟨N + 1, hterm_bound⟩)
      set H : Matrix n n ℂ := ∑' k : ℕ, (Y ^ k)ᴴ * (Y ^ k) with hH_def
      have hsum_shift : Summable (fun k : ℕ ↦ (Y ^ (k + 1))ᴴ * (Y ^ (k + 1))) :=
        (summable_nat_add_iff 1).mpr hsum_Y
      have hH_split : H = 1 + ∑' k : ℕ, (Y ^ (k + 1))ᴴ * (Y ^ (k + 1)) := by
        rw [hH_def, hsum_Y.tsum_eq_zero_add]; simp
      have htail_eq : (∑' k : ℕ, (Y ^ (k + 1))ᴴ * (Y ^ (k + 1))) = Yᴴ * H * Y := by
        have hid : (fun k : ℕ ↦ (Y ^ (k + 1))ᴴ * (Y ^ (k + 1))) =
            fun k ↦ Yᴴ * ((Y ^ k)ᴴ * (Y ^ k)) * Y := by
          ext k; simp [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hid, (hsum_Y.mul_left Yᴴ).tsum_mul_right Y, hsum_Y.tsum_mul_left Yᴴ, ← hH_def]
      have hH_posDef : H.PosDef := by
        rw [hH_split]
        exact Matrix.PosDef.one.add_posSemidef
          (isClosed_setOfPred_posSemidef.mem_of_tendsto hsum_shift.hasSum.tendsto_sum_nat
            (Eventually.of_forall fun _ ↦
              Matrix.posSemidef_sum _ fun _ _ ↦ Matrix.posSemidef_conjTranspose_mul_self _))
      have hnorm_le : ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖ ≤ γ := by
        rw [← ellipsoidalConj_def, norm_ellipsoidalConj_le_iff_of_posDef hH_posDef X hγ_pos.le]
        have hX_eq : X = (γ : ℂ) • Y := by
          simp [Y, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hγ_pos.ne' : (γ : ℂ) ≠ 0)]
        have hXY : Xᴴ * H * X = (γ ^ 2 : ℝ) • (Yᴴ * H * Y) := by
          simp only [hX_eq, Complex.coe_smul, Matrix.conjTranspose_smul, star_trivial,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
        have hdiff : H - Yᴴ * H * Y = 1 := by
          rw [← htail_eq, hH_split, add_sub_cancel_right]
        rw [hXY, ← smul_sub, hdiff]
        exact Matrix.PosSemidef.one.smul (sq_nonneg γ)
      exact (csInf_le hT_bdd ⟨H, hH_posDef, rfl⟩).trans hnorm_le
    · refine le_csInf hT_ne ?_
      rintro _ ⟨H, hH, rfl⟩
      obtain ⟨μ, z, hz_ne, hXz, hμ_norm, _⟩ := exists_eigenvector_norm_eq_spectralRadius X
      have hRdet := (Matrix.isUnit_iff_isUnit_det _).mp (hH.isStrictlyPositive.isUnit_cfcSqrt H)
      let w : n → ℂ := CFC.sqrt H *ᵥ z
      have hw_ne : w ≠ 0 := fun hw0 ↦ hz_ne <| by
        have hRw : CFC.sqrt H *ᵥ z = 0 := hw0
        calc z = ((CFC.sqrt H)⁻¹ * CFC.sqrt H) *ᵥ z := by
              rw [Matrix.nonsing_inv_mul _ hRdet, Matrix.one_mulVec]
          _ = (CFC.sqrt H)⁻¹ *ᵥ (CFC.sqrt H *ᵥ z) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hRw, Matrix.mulVec_zero]
      have hw_eig : (CFC.sqrt H * X * (CFC.sqrt H)⁻¹) *ᵥ w = μ • w := by
        simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRdet,
          Matrix.mul_one]
        rw [← Matrix.mulVec_mulVec, hXz, Matrix.mulVec_smul]
      have hw_pos : 0 < ‖WithLp.toLp 2 w‖ := norm_pos_iff.mpr (toLp_ne_zero hw_ne)
      have hbound : r * ‖WithLp.toLp 2 w‖ ≤
          ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖ * ‖WithLp.toLp 2 w‖ := calc
        r * ‖WithLp.toLp 2 w‖ = ‖μ • WithLp.toLp 2 w‖ := by rw [norm_smul, hμ_norm, hr_def]
        _ = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
              (CFC.sqrt H * X * (CFC.sqrt H)⁻¹) (WithLp.toLp 2 w)‖ :=
            congrArg norm (WithLp.ofLp_injective 2 hw_eig.symm)
        _ ≤ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖ * ‖WithLp.toLp 2 w‖ := by
            rw [← Matrix.l2_opNorm_toEuclideanCLM]
            exact (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
              (CFC.sqrt H * X * (CFC.sqrt H)⁻¹)).le_opNorm _
      exact le_of_mul_le_mul_right hbound hw_pos

/-- **Single-matrix reduction**: for every complex `n × n` matrix `X`,
`covRadius {0, X} = (spectralRadius ℂ X).toReal`. -/
@[simp, grind =]
theorem covRadius_pair_zero_eq_spectralRadius (X : Matrix n n ℂ) :
    covRadius ({0, X} : Set (Matrix n n ℂ)) = (spectralRadius ℂ X).toReal := by
  classical
  have hK : IsCompact ({0, X} : Set (Matrix n n ℂ)) :=
    ((Set.finite_singleton X).insert 0).isCompact
  rw [covRadius_eq_sInf_sSup_ellipsoidalNorm hK (Set.mem_insert 0 {X}),
    ← sInf_ellipsoidalNorm_eq_spectralRadius X]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun H ↦ and_congr_right fun _ ↦ ?_
  have himg : ((fun Y : Matrix n n ℂ ↦ ‖CFC.sqrt H * Y * (CFC.sqrt H)⁻¹‖) ''
      ({0, X} : Set (Matrix n n ℂ))) = {0, ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖} := by simp
  rw [himg, csSup_pair, max_eq_right (norm_nonneg _)]

end SingleMatrixSpectralRadius

end Papers.arxiv_2609_06275
