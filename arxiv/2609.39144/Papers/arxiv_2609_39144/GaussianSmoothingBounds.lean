module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39144.GaussianSmoothing
public import Papers.arxiv_2609_39144.Metrics
public import Papers.arxiv_2609_39144.Setup

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Analysis.Matrix.MetricEquivalence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Quantitative Hessian and Taylor Bounds for Gaussian Smoothing (`arxiv-2609.39144`)

Formalization of the unlabelled Gaussian convolution derivative bounds in Appendix F
(`\label{app:smoothing}`, `main.tex` L1280--1350) of Junghoon Seo, *Sharp Stationary Gaussian
Approximation for Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- `gaussianSmoothBoundTwo`, `norm_fderiv_fderiv_gaussianSmoothTarget_le`, and
  `opNorm_hessianMatrix_gaussianSmoothTarget_le` (`\eqref{eq:a2}`).
- `gaussianSmoothBoundThree`, `norm_fderiv_fderiv_gaussianSmoothTarget_sub_le`, and
  `opNorm_hessianMatrix_gaussianSmoothTarget_sub_le` (`\eqref{eq:a3}`).
- `abs_taylor_gaussianSmoothTarget_le` (`\eqref{eq:taylor-psi}`).

## Source correspondence

- Appendix F (`app:smoothing`, `main.tex` L1280--1350): unlabelled Gaussian convolution
  derivative bounds, establishing `\eqref{eq:a2}` (`L1284--1285`), `\eqref{eq:a3}`
  (`L1288--1289`), and the second-order Taylor bound `\eqref{eq:taylor-psi}` (`L1292--1297`).

## Formalization Notes

None. All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_39144

/-! ### 1. Positive-Definite Matrix, Operator Norm, and Gaussian Moment Helpers -/

section Helpers

private lemma posDef_of_smul_one_le {d : ℕ} {c : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hc : 0 < c) (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S) : S.PosDef := by
  have hsub : (S - c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.le_iff.mp hlo
  have hc1 : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hc
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsymm : S.IsHermitian := by
    have heq : S = (S - c • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        c • (1 : Matrix (Fin d) (Fin d) ℝ) := (sub_add_cancel _ _).symm
    rw [heq]
    exact hsub.isHermitian.add hc1.isHermitian
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  have h1 := hsub.dotProduct_mulVec_nonneg x
  have h2 := hc1.dotProduct_mulVec_pos hx
  simp only [star_trivial] at h1 h2 ⊢
  simp only [Matrix.sub_mulVec, dotProduct_sub] at h1
  linarith

private lemma minEigenvalue_ge_of_smul_one_le {d : ℕ} [NeZero d] {c : ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S) :
    c ≤ hS.isHermitian.minEigenvalue := by
  obtain ⟨i, hi⟩ := hS.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  let v := hS.isHermitian.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hS.isHermitian.eigenvectorBasis.norm_eq_one i
  have hsub : (S - c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.le_iff.mp hlo
  have hnonneg : 0 ≤ ⟪v, (S - c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simpa only [star_trivial] using hsub.dotProduct_mulVec_nonneg v.ofLp
  have heig : S.toEuclideanLin v = (hS.isHermitian.eigenvalues i) • v :=
    Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hS.isHermitian i
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
    simp [Matrix.toEuclideanLin]
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, heig, h1, inner_sub_right,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
    mul_one, hi] at hnonneg
  linarith

private lemma inner_inv_toEuclideanLin_le_of_smul_one_le {d : ℕ} {c : ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hc : 0 < c)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ ≤ c⁻¹ * ‖u‖ ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    have hu : u = 0 := Subsingleton.elim u 0
    simp [hu]
  · have : NeZero d := ⟨hd⟩
    have hS : S.PosDef := posDef_of_smul_one_le hc hlo
    have hmin := minEigenvalue_ge_of_smul_one_le hS hlo
    have hbound := (hS.inv_quadratic_bounds u).2
    have hinv : hS.isHermitian.minEigenvalue⁻¹ ≤ c⁻¹ := inv_anti₀ hc hmin
    exact hbound.trans (mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖u‖))

private lemma opNorm_le_of_forall_inner_le {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ u v : EuclideanSpace ℝ (Fin d), |⟪B u, v⟫_ℝ| ≤ M * ‖u‖ * ‖v‖) : ‖B‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound B hM fun u ↦ ?_
  by_cases hBu : B u = 0
  · rw [hBu, norm_zero]
    exact mul_nonneg hM (norm_nonneg u)
  · have hpos : 0 < ‖B u‖ := norm_pos_iff.mpr hBu
    let v : EuclideanSpace ℝ (Fin d) := ‖B u‖⁻¹ • B u
    have hv : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hin : ⟪B u, v⟫_ℝ = ‖B u‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    have hle := (le_abs_self _).trans (hB u v)
    rw [hin, hv, mul_one] at hle
    exact hle

private lemma opNorm_fderiv_two_le_of_apply {d : ℕ}
    {D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ u v : EuclideanSpace ℝ (Fin d), |D u v| ≤ M * ‖u‖ * ‖v‖) : ‖D‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound D hM fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound (D u) (mul_nonneg hM (norm_nonneg u)) fun v ↦ ?_
  simpa only [Real.norm_eq_abs] using hD u v

private lemma inner_posSemidef_nonneg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪w, S.toEuclideanLin w⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg w.ofLp

private lemma toEuclideanLin_mul_inv_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (u : EuclideanSpace ℝ (Fin d)) :
    S.toEuclideanLin (S⁻¹.toEuclideanLin u) = u := by
  have hmul : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have heq : (S * S⁻¹).toEuclideanLin u = (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin u := by
    rw [hmul]
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] at heq
  simpa [Matrix.toEuclideanLin] using heq

private lemma map_inner_multivariateGaussian_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (w : EuclideanSpace ℝ (Fin d)) :
    (ProbabilityTheory.multivariateGaussian 0 S).map (fun g ↦ ⟪w, g⟫_ℝ) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal ⟪w, S.toEuclideanLin w⟫_ℝ) := by
  have : IsFiniteMeasure (ProbabilityTheory.gaussianReal 0
      (Real.toNNReal ⟪w, S.toEuclideanLin w⟫_ℝ)) := inferInstance
  apply Measure.ext_of_charFun
  ext t
  have hmeas : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪w, g⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop), charFun_gaussianReal]
  have hcf : (∫ g : EuclideanSpace ℝ (Fin d),
        Complex.exp (↑t * ↑⟪w, g⟫_ℝ * Complex.I)
        ∂ProbabilityTheory.multivariateGaussian 0 S) =
      charFun (ProbabilityTheory.multivariateGaussian 0 S) (t • w) := by
    rw [charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only
    have hpt : t * ⟪w, g⟫_ℝ = ⟪g, t • w⟫_ℝ := by
      rw [real_inner_comm, ← inner_smul_right]
    rw [← Complex.ofReal_mul, hpt]
  rw [hcf, charFun_multivariateGaussian hS]
  congr 1
  have hdot : (t • w).ofLp ⬝ᵥ S *ᵥ (t • w).ofLp = t ^ 2 * ⟪w, S.toEuclideanLin w⟫_ℝ := by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    ring
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    Real.coe_toNNReal _ (inner_posSemidef_nonneg hS w)]
  rw [hdot]
  push_cast
  ring

private lemma inner_toEuclideanLin_hessianMatrix_eq {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x u v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (hessianMatrix f x).toEuclideanLin u⟫_ℝ = fderiv ℝ (fderiv ℝ f) x u v := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hu : u = ∑ j : Fin d, u j • b j := by
    ext i
    simp [b, EuclideanSpace.basisFun_apply, Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ i : Fin d, v i • b i := by
    ext k
    simp [b, EuclideanSpace.basisFun_apply, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hu, hv]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, b, EuclideanSpace.basisFun_apply]
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hessianMatrix_apply]
  ring

private lemma opNorm_hessianMatrix_le_opNorm_fderiv_fderiv {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖hessianMatrix f x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine opNorm_le_of_forall_inner_le (norm_nonneg _) fun u v ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, real_inner_comm, inner_toEuclideanLin_hessianMatrix_eq]
  calc |fderiv ℝ (fderiv ℝ f) x u v|
      ≤ ‖fderiv ℝ (fderiv ℝ f) x u‖ * ‖v‖ := by
        simpa only [Real.norm_eq_abs] using (fderiv ℝ (fderiv ℝ f) x u).le_opNorm v
    _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) x).le_opNorm u) (norm_nonneg v)
    _ = ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖ * ‖v‖ := by ring

private lemma opNorm_hessianMatrix_sub_le_opNorm_fderiv_fderiv {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hessianMatrix f x - hessianMatrix f y‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine opNorm_le_of_forall_inner_le (norm_nonneg _) fun u v ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, real_inner_comm, map_sub, LinearMap.sub_apply, inner_sub_right,
    inner_toEuclideanLin_hessianMatrix_eq, inner_toEuclideanLin_hessianMatrix_eq]
  have hsub : fderiv ℝ (fderiv ℝ f) x u v - fderiv ℝ (fderiv ℝ f) y u v =
      (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) u v := rfl
  rw [hsub]
  calc |(fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) u v|
      ≤ ‖(fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) u‖ * ‖v‖ := by
        simpa only [Real.norm_eq_abs] using
          ((fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) u).le_opNorm v
    _ ≤ (‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          ((fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y).le_opNorm u) (norm_nonneg v)
    _ = ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ * ‖u‖ * ‖v‖ := by ring

private lemma integrable_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun x : ℝ ↦ x ^ k) (ProbabilityTheory.gaussianReal m v) := by
  have h4 : Integrable (fun x : ℝ ↦ ‖x‖ ^ 4) (ProbabilityTheory.gaussianReal m v) := by
    simpa using (memLp_id_gaussianReal (μ := m) (v := v) 4).integrable_norm_pow
      (by decide : (4 : ℕ) ≠ 0)
  refine ((integrable_const (1 : ℝ)).add h4).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hle : |x| ^ k ≤ 1 + ‖x‖ ^ 4 := by
    rcases le_total |x| 1 with h1 | h1
    · have : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
      linarith [pow_nonneg (norm_nonneg x) 4]
    · have : |x| ^ k ≤ |x| ^ 4 := pow_le_pow_right₀ h1 hk
      simpa [Real.norm_eq_abs] using le_add_of_nonneg_of_le zero_le_one this
  exact hle

private lemma integral_odd_gaussianReal (v : ℝ≥0) {n : ℕ} (hn : n = 1 ∨ n = 3) :
    ∫ x : ℝ, x ^ n ∂(ProbabilityTheory.gaussianReal 0 v) = 0 := by
  have hmap : (ProbabilityTheory.gaussianReal 0 v).map (fun x : ℝ ↦ -x) =
      ProbabilityTheory.gaussianReal 0 v := by
    have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 v 0 (-1)
    simpa using h
  have heq : ∫ x : ℝ, x ^ n ∂(ProbabilityTheory.gaussianReal 0 v) =
      ∫ x : ℝ, (-x) ^ n ∂(ProbabilityTheory.gaussianReal 0 v) := by
    conv_lhs => rw [← hmap]
    exact integral_map (f := fun x : ℝ ↦ x ^ n) measurable_neg.aemeasurable
      ((continuous_id.pow n).aestronglyMeasurable)
  have hneg : ∫ x : ℝ, (-x) ^ n ∂(ProbabilityTheory.gaussianReal 0 v) =
      -(∫ x : ℝ, x ^ n ∂(ProbabilityTheory.gaussianReal 0 v)) := by
    have hpow : (fun x : ℝ ↦ (-x) ^ n) = fun x : ℝ ↦ -(x ^ n) := by
      ext x
      rcases hn with rfl | rfl <;> ring
    rw [hpow, integral_neg]
  linarith

private lemma prod_gaussianReal_map_toLp {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    ((ProbabilityTheory.gaussianReal 0 (Real.toNNReal v₁)).prod
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal v₂))).map
      (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) =
      ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal ![v₁, v₂]) := by
  have hD : (Matrix.diagonal ![v₁, v₂]).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp [hv₁, hv₂]
  let ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
  have hψ_cont : Continuous ψ :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)
  have : IsFiniteMeasure (((ProbabilityTheory.gaussianReal 0 (Real.toNNReal v₁)).prod
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal v₂))).map ψ) :=
    Measure.isFiniteMeasure_map _ ψ
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hψ_cont.measurable.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hD]
  have hsplit : (fun p : ℝ × ℝ ↦
      Complex.exp (↑⟪ψ p, t⟫_ℝ * Complex.I)) =
      fun p ↦ Complex.exp (↑(t 0 * p.1) * Complex.I) *
        Complex.exp (↑(t 1 * p.2) * Complex.I) := by
    ext p
    have hin : ⟪ψ p, t⟫_ℝ = t 0 * p.1 + t 1 * p.2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [ψ, RCLike.inner_apply]
    rw [hin, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hsplit, integral_prod_mul (L := ℂ)
    (fun x : ℝ ↦ Complex.exp (↑(t 0 * x) * Complex.I))
    (fun y : ℝ ↦ Complex.exp (↑(t 1 * y) * Complex.I))]
  simp_rw [Complex.ofReal_mul]
  rw [← charFun_apply_real, ← charFun_apply_real,
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have hquad : t.ofLp ⬝ᵥ Matrix.diagonal ![v₁, v₂] *ᵥ t.ofLp =
      v₁ * t 0 ^ 2 + v₂ * t 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    ring
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, mul_zero,
    Real.coe_toNNReal _ hv₁, Real.coe_toNNReal _ hv₂]
  rw [hquad]
  push_cast
  ring

private lemma multivariateGaussian_map_pair_ortho {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {a r : EuclideanSpace ℝ (Fin d)}
    (hortho : ⟪a, S.toEuclideanLin r⟫_ℝ = 0) :
    (ProbabilityTheory.multivariateGaussian 0 S).map (fun g ↦ (⟪a, g⟫_ℝ, ⟪r, g⟫_ℝ)) =
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal ⟪a, S.toEuclideanLin a⟫_ℝ)).prod
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal ⟪r, S.toEuclideanLin r⟫_ℝ)) := by
  let v₁ := ⟪a, S.toEuclideanLin a⟫_ℝ
  let v₂ := ⟪r, S.toEuclideanLin r⟫_ℝ
  have hv₁ : 0 ≤ v₁ := inner_posSemidef_nonneg hS a
  have hv₂ : 0 ≤ v₂ := inner_posSemidef_nonneg hS r
  have hD : (Matrix.diagonal ![v₁, v₂]).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp [hv₁, hv₂]
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2) :=
    fun g ↦ WithLp.toLp 2 ![⟪a, g⟫_ℝ, ⟪r, g⟫_ℝ]
  have hf_cont : Continuous f :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.inner
          (continuous_id : Continuous fun g : EuclideanSpace ℝ (Fin d) ↦ g)
      · exact continuous_const.inner
          (continuous_id : Continuous fun g : EuclideanSpace ℝ (Fin d) ↦ g))
  have hf_eq : (ProbabilityTheory.multivariateGaussian 0 S).map f =
      ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal ![v₁, v₂]) := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_apply, integral_map hf_cont.measurable.aemeasurable (by fun_prop),
      charFun_multivariateGaussian hD]
    have hcf : (∫ g : EuclideanSpace ℝ (Fin d), Complex.exp (↑⟪f g, t⟫_ℝ * Complex.I)
          ∂ProbabilityTheory.multivariateGaussian 0 S) =
        charFun (ProbabilityTheory.multivariateGaussian 0 S) (t 0 • a + t 1 • r) := by
      rw [charFun_apply]
      have hin (g : EuclideanSpace ℝ (Fin d)) : ⟪f g, t⟫_ℝ = ⟪g, t 0 • a + t 1 • r⟫_ℝ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [inner_add_right, inner_smul_right, f, RCLike.inner_apply, conj_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_comm g a, real_inner_comm g r]
      refine integral_congr_ae (ae_of_all _ fun g ↦ by dsimp only; rw [hin g])
    rw [hcf, charFun_multivariateGaussian hS]
    congr 1
    have hdot₁ : (t 0 • a + t 1 • r).ofLp ⬝ᵥ S *ᵥ (t 0 • a + t 1 • r).ofLp =
        v₁ * t 0 ^ 2 + v₂ * t 1 ^ 2 := by
      have h1 : ⟪r, S.toEuclideanLin a⟫_ℝ = 0 :=
        (Matrix.inner_toEuclideanLin_comm hS.isHermitian r a).trans
          ((real_inner_comm _ _).trans hortho)
      rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply, map_add, map_smul, map_smul]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
      rw [hortho, h1]
      dsimp only [v₁, v₂]
      ring
    have hdot₂ : t.ofLp ⬝ᵥ Matrix.diagonal ![v₁, v₂] *ᵥ t.ofLp =
        v₁ * t 0 ^ 2 + v₂ * t 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
      ring
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    rw [hdot₁, hdot₂]
  have hp_eq := hf_eq.trans (prod_gaussianReal_map_toLp hv₁ hv₂).symm
  let π₂ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (x 0, x 1)
  have hπ₂_meas : Measurable π₂ :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).measurable
  have h_toLp_meas : Measurable
      (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) :=
    ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
    ).measurable
  have hcomp₁ : π₂ ∘ f = fun g ↦ (⟪a, g⟫_ℝ, ⟪r, g⟫_ℝ) := by
    ext g <;> simp [π₂, f]
  have hcomp₂ : π₂ ∘ (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) =
      id := by
    ext p <;> simp [π₂]
  have hmap := congrArg (Measure.map π₂) hp_eq
  rw [Measure.map_map hπ₂_meas hf_cont.measurable,
    Measure.map_map hπ₂_meas h_toLp_meas, hcomp₁, hcomp₂, Measure.map_id] at hmap
  exact hmap

private lemma integral_sq_gaussianScore {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (u v : EuclideanSpace ℝ (Fin d)) :
    ∫ g, (⟪u, S⁻¹.toEuclideanLin g⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin g⟫_ℝ -
        ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ) ^ 2
      ∂(ProbabilityTheory.multivariateGaussian 0 S) =
      ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ +
        ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ ^ 2 := by
  let a := S⁻¹.toEuclideanLin u
  let b := S⁻¹.toEuclideanLin v
  let v₁ := ⟪a, S.toEuclideanLin a⟫_ℝ
  have hv₁_nn : 0 ≤ v₁ := inner_posSemidef_nonneg hS.posSemidef a
  have ha_eq (g : EuclideanSpace ℝ (Fin d)) : ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ = ⟪a, g⟫_ℝ := by
    dsimp only [a]
    exact Matrix.inner_toEuclideanLin_comm hS.inv.isHermitian u g
  have hb_eq (g : EuclideanSpace ℝ (Fin d)) : ⟪v, S⁻¹.toEuclideanLin g⟫_ℝ = ⟪b, g⟫_ℝ := by
    dsimp only [b]
    exact Matrix.inner_toEuclideanLin_comm hS.inv.isHermitian v g
  have hSa : S.toEuclideanLin a = u := toEuclideanLin_mul_inv_self hS u
  have hSb : S.toEuclideanLin b = v := toEuclideanLin_mul_inv_self hS v
  have hv₁_eq : v₁ = ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ := by
    dsimp only [v₁]; rw [hSa, real_inner_comm]
  have hvv_eq : ⟪b, S.toEuclideanLin b⟫_ℝ = ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ := by
    rw [hSb, real_inner_comm]
  have huv_eq : ⟪a, S.toEuclideanLin b⟫_ℝ = ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ := by
    rw [hSb, ha_eq]
  rcases eq_or_lt_of_le hv₁_nn with hv₁0 | hv₁_pos
  · have ha0 : a = 0 := by
      by_contra hne
      have hdot : 0 < a.ofLp ⬝ᵥ S *ᵥ a.ofLp := hS.dotProduct_mulVec_pos (by
        intro h0; apply hne; exact congrArg (WithLp.toLp 2) h0)
      rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply] at hdot
      linarith [hv₁0]
    have hu0 : u = 0 := by rw [← hSa, ha0, map_zero]
    simp [hu0]
  · let k := ⟪a, S.toEuclideanLin b⟫_ℝ / v₁
    let r := b - k • a
    let v₂ := ⟪r, S.toEuclideanLin r⟫_ℝ
    have hortho : ⟪a, S.toEuclideanLin r⟫_ℝ = 0 := by
      dsimp only [r]
      rw [map_sub, map_smul, inner_sub_right, inner_smul_right]
      dsimp only [k]
      rw [show ⟪a, S.toEuclideanLin a⟫_ℝ = v₁ from rfl, div_mul_cancel₀ _ hv₁_pos.ne', sub_self]
    have hvv_split : ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ = k ^ 2 * v₁ + v₂ := by
      have h1 : ⟪r, S.toEuclideanLin a⟫_ℝ = 0 :=
        (Matrix.inner_toEuclideanLin_comm hS.isHermitian r a).trans
          ((real_inner_comm _ _).trans hortho)
      rw [← hvv_eq, show b = k • a + r by dsimp only [r]; abel]
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [hortho, h1, conj_trivial, mul_zero, add_zero]
      dsimp only [v₁, v₂]
      ring
    have hk_eq : k * v₁ = ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ := by
      dsimp only [k]
      rw [div_mul_cancel₀ _ hv₁_pos.ne', huv_eq]
    have hrew : (fun g : EuclideanSpace ℝ (Fin d) ↦
        (⟪u, S⁻¹.toEuclideanLin g⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin g⟫_ℝ -
          ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ) ^ 2) =
        fun g ↦ (⟪a, g⟫_ℝ * (k * ⟪a, g⟫_ℝ + ⟪r, g⟫_ℝ) - k * v₁) ^ 2 := by
      ext g
      rw [ha_eq, hb_eq, ← hk_eq, show b = k • a + r by dsimp only [r]; abel,
        inner_add_left, inner_smul_left, conj_trivial]
    have hmeas_pair : Measurable fun g : EuclideanSpace ℝ (Fin d) ↦ (⟪a, g⟫_ℝ, ⟪r, g⟫_ℝ) :=
      ((continuous_const.inner continuous_id).prodMk
        (continuous_const.inner continuous_id)).measurable
    let μ₁ := ProbabilityTheory.gaussianReal 0 (Real.toNNReal v₁)
    let μ₂ := ProbabilityTheory.gaussianReal 0 (Real.toNNReal v₂)
    have himap : ∫ g, (⟪a, g⟫_ℝ * (k * ⟪a, g⟫_ℝ + ⟪r, g⟫_ℝ) - k * v₁) ^ 2
          ∂(ProbabilityTheory.multivariateGaussian 0 S) =
        ∫ p : ℝ × ℝ, (p.1 * (k * p.1 + p.2) - k * v₁) ^ 2
          ∂((ProbabilityTheory.multivariateGaussian 0 S).map fun g ↦ (⟪a, g⟫_ℝ, ⟪r, g⟫_ℝ)) :=
      (integral_map (f := fun p : ℝ × ℝ ↦ (p.1 * (k * p.1 + p.2) - k * v₁) ^ 2)
        hmeas_pair.aemeasurable
        (((continuous_fst.mul ((continuous_const.mul continuous_fst).add
          continuous_snd)).sub continuous_const).pow 2).aestronglyMeasurable).symm
    rw [hrew, himap, multivariateGaussian_map_pair_ortho hS.posSemidef hortho]
    have hpoly : (fun p : ℝ × ℝ ↦ (p.1 * (k * p.1 + p.2) - k * v₁) ^ 2) =
        fun p ↦ (k ^ 2 * p.1 ^ 4 - 2 * k ^ 2 * v₁ * p.1 ^ 2 + k ^ 2 * v₁ ^ 2) +
          (2 * k * p.1 ^ 3 - 2 * k * v₁ * p.1) * p.2 + p.1 ^ 2 * p.2 ^ 2 := by
      ext p; ring
    have hi1 : Integrable (fun x : ℝ ↦ x ^ 1) μ₁ := integrable_pow_gaussianReal 0 _ 1 (by omega)
    have hi2 : Integrable (fun x : ℝ ↦ x ^ 2) μ₁ := integrable_pow_gaussianReal 0 _ 2 (by omega)
    have hi3 : Integrable (fun x : ℝ ↦ x ^ 3) μ₁ := integrable_pow_gaussianReal 0 _ 3 (by omega)
    have hi4 : Integrable (fun x : ℝ ↦ x ^ 4) μ₁ := integrable_pow_gaussianReal 0 _ 4 (by omega)
    have hj1 : Integrable (fun y : ℝ ↦ y ^ 1) μ₂ := integrable_pow_gaussianReal 0 _ 1 (by omega)
    have hj2 : Integrable (fun y : ℝ ↦ y ^ 2) μ₂ := integrable_pow_gaussianReal 0 _ 2 (by omega)
    have hprod_int {A B : ℝ → ℝ} (hAm : Measurable A) (hBm : Measurable B)
        (hAi : Integrable A μ₁) (hBi : Integrable B μ₂) :
        Integrable (fun p : ℝ × ℝ ↦ A p.1 * B p.2) (μ₁.prod μ₂) := by
      refine (integrable_prod_iff (f := fun p : ℝ × ℝ ↦ A p.1 * B p.2)
        ((hAm.comp measurable_fst).mul (hBm.comp measurable_snd)).aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun x ↦ hBi.const_mul (A x), ?_⟩
      have heq : (fun x : ℝ ↦ ∫ y : ℝ, ‖A x * B y‖ ∂μ₂) =
          fun x ↦ ‖A x‖ * ∫ y : ℝ, ‖B y‖ ∂μ₂ := by
        ext x
        simp_rw [norm_mul, integral_const_mul]
      rw [heq]
      exact hAi.norm.mul_const _
    have hI0 : Integrable (fun _ : ℝ × ℝ ↦ k ^ 2 * v₁ ^ 2) (μ₁.prod μ₂) := integrable_const _
    have hI4 : Integrable (fun p : ℝ × ℝ ↦ k ^ 2 * p.1 ^ 4) (μ₁.prod μ₂) := by
      simpa only [mul_one] using (hprod_int (A := fun x : ℝ ↦ x ^ 4) (B := fun _ : ℝ ↦ (1 : ℝ))
        (measurable_id.pow_const 4) measurable_const hi4 (integrable_const 1)).const_mul (k ^ 2)
    have hI2 : Integrable (fun p : ℝ × ℝ ↦ 2 * k ^ 2 * v₁ * p.1 ^ 2) (μ₁.prod μ₂) := by
      simpa only [mul_one] using (hprod_int (A := fun x : ℝ ↦ x ^ 2) (B := fun _ : ℝ ↦ (1 : ℝ))
        (measurable_id.pow_const 2) measurable_const hi2 (integrable_const 1)).const_mul
        (2 * k ^ 2 * v₁)
    have hI12 : Integrable (fun p : ℝ × ℝ ↦ (2 * k * p.1 ^ 3 - 2 * k * v₁ * p.1) * p.2)
        (μ₁.prod μ₂) := by
      have hi1' : Integrable (fun x : ℝ ↦ x) μ₁ := by simpa only [pow_one] using hi1
      have hj1' : Integrable (fun y : ℝ ↦ y) μ₂ := by simpa only [pow_one] using hj1
      exact hprod_int (A := fun x : ℝ ↦ 2 * k * x ^ 3 - 2 * k * v₁ * x) (B := fun y : ℝ ↦ y)
        (((measurable_id.pow_const 3).const_mul _).sub (measurable_id.const_mul _)) measurable_id
        ((hi3.const_mul (2 * k)).sub (hi1'.const_mul (2 * k * v₁))) hj1'
    have hI22 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2) (μ₁.prod μ₂) :=
      hprod_int (A := fun x : ℝ ↦ x ^ 2) (B := fun y : ℝ ↦ y ^ 2)
        (measurable_id.pow_const 2) (measurable_id.pow_const 2) hi2 hj2
    have hA_int : Integrable (fun p : ℝ × ℝ ↦
        (k ^ 2 * p.1 ^ 4 - 2 * k ^ 2 * v₁ * p.1 ^ 2) + k ^ 2 * v₁ ^ 2) (μ₁.prod μ₂) :=
      (hI4.sub hI2).add hI0
    rw [hpoly]
    rw [integral_add
      (f := fun p : ℝ × ℝ ↦ (k ^ 2 * p.1 ^ 4 - 2 * k ^ 2 * v₁ * p.1 ^ 2 + k ^ 2 * v₁ ^ 2) +
        (2 * k * p.1 ^ 3 - 2 * k * v₁ * p.1) * p.2)
      (g := fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2) (hA_int.add hI12) hI22]
    rw [integral_add
      (f := fun p : ℝ × ℝ ↦ k ^ 2 * p.1 ^ 4 - 2 * k ^ 2 * v₁ * p.1 ^ 2 + k ^ 2 * v₁ ^ 2)
      (g := fun p : ℝ × ℝ ↦ (2 * k * p.1 ^ 3 - 2 * k * v₁ * p.1) * p.2) hA_int hI12]
    rw [integral_add
      (f := fun p : ℝ × ℝ ↦ k ^ 2 * p.1 ^ 4 - 2 * k ^ 2 * v₁ * p.1 ^ 2)
      (g := fun _ : ℝ × ℝ ↦ k ^ 2 * v₁ ^ 2) (hI4.sub hI2) hI0]
    rw [integral_sub
      (f := fun p : ℝ × ℝ ↦ k ^ 2 * p.1 ^ 4)
      (g := fun p : ℝ × ℝ ↦ 2 * k ^ 2 * v₁ * p.1 ^ 2) hI4 hI2]
    have h_m4 : ∫ p : ℝ × ℝ, k ^ 2 * p.1 ^ 4 ∂(μ₁.prod μ₂) = k ^ 2 * (3 * v₁ ^ 2) := by
      have : (fun p : ℝ × ℝ ↦ k ^ 2 * p.1 ^ 4) = fun p ↦ (k ^ 2 * p.1 ^ 4) * (1 : ℝ) := by
        ext p; ring
      rw [this, integral_prod_mul (L := ℝ) (fun x : ℝ ↦ k ^ 2 * x ^ 4) (fun _ : ℝ ↦ (1 : ℝ)),
        integral_const_mul, integral_const, probReal_univ, one_smul, mul_one]
      have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 (Real.toNNReal v₁)
      simp only [sub_zero, Real.coe_toNNReal _ hv₁_pos.le] at h4
      rw [h4]
    have h_m2 : ∫ p : ℝ × ℝ, 2 * k ^ 2 * v₁ * p.1 ^ 2 ∂(μ₁.prod μ₂) =
        2 * k ^ 2 * v₁ * v₁ := by
      have : (fun p : ℝ × ℝ ↦ 2 * k ^ 2 * v₁ * p.1 ^ 2) =
          fun p ↦ (2 * k ^ 2 * v₁ * p.1 ^ 2) * (1 : ℝ) := by ext p; ring
      rw [this, integral_prod_mul (L := ℝ) (fun x : ℝ ↦ 2 * k ^ 2 * v₁ * x ^ 2)
          (fun _ : ℝ ↦ (1 : ℝ)),
        integral_const_mul, integral_const, probReal_univ, one_smul, mul_one]
      have h2 := TauCeti.Probability.integral_sq_gaussianReal 0 (Real.toNNReal v₁)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.coe_toNNReal _ hv₁_pos.le] at h2
      rw [h2]
    have h_m0 : ∫ _p : ℝ × ℝ, k ^ 2 * v₁ ^ 2 ∂(μ₁.prod μ₂) = k ^ 2 * v₁ ^ 2 := by simp
    have h_cross : ∫ p : ℝ × ℝ, (2 * k * p.1 ^ 3 - 2 * k * v₁ * p.1) * p.2 ∂(μ₁.prod μ₂) =
        0 := by
      rw [integral_prod_mul (L := ℝ) (fun x : ℝ ↦ 2 * k * x ^ 3 - 2 * k * v₁ * x) (fun y : ℝ ↦ y)]
      have hy0 : ∫ y : ℝ, y ∂μ₂ = 0 := by
        simpa only [pow_one] using integral_odd_gaussianReal (Real.toNNReal v₂) (Or.inl rfl)
      rw [hy0, mul_zero]
    have h_sq2 : ∫ p : ℝ × ℝ, p.1 ^ 2 * p.2 ^ 2 ∂(μ₁.prod μ₂) = v₁ * v₂ := by
      rw [integral_prod_mul (L := ℝ) (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2)]
      have hx2 := TauCeti.Probability.integral_sq_gaussianReal 0 (Real.toNNReal v₁)
      have hy2 := TauCeti.Probability.integral_sq_gaussianReal 0 (Real.toNNReal v₂)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hx2 hy2
      rw [hx2, hy2, Real.coe_toNNReal v₁ hv₁_pos.le,
        Real.coe_toNNReal v₂ (inner_posSemidef_nonneg hS.posSemidef r)]
    rw [h_m4, h_m2, h_m0, h_cross, h_sq2, ← hv₁_eq, hvv_split, ← hk_eq]
    ring

private lemma inner_inv_sq_le_mul {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ ^ 2 ≤
      ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ := by
  have hu_nn : 0 ≤ ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ :=
    inner_posSemidef_nonneg hS.inv.posSemidef u
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · have hu_eq : u = 0 := by
      by_contra hne
      have hdot : 0 < u.ofLp ⬝ᵥ S⁻¹ *ᵥ u.ofLp := hS.inv.dotProduct_mulVec_pos (by
        intro h0; apply hne; exact congrArg (WithLp.toLp 2) h0)
      rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply] at hdot
      linarith [hu0]
    simp [hu_eq]
  · let t : ℝ := ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ / ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ
    have hnn := inner_posSemidef_nonneg hS.inv.posSemidef (v - t • u)
    have hvu : ⟪v, S⁻¹.toEuclideanLin u⟫_ℝ = ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ :=
      (real_inner_comm _ _).trans (Matrix.inner_toEuclideanLin_comm hS.inv.isHermitian u v).symm
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, hvu] at hnn
    simp only [conj_trivial] at hnn
    have heq : ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ - t * ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ -
        (t * ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ - t * (t * ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ)) =
        ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ - ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ ^ 2 /
          ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ := by
      dsimp only [t]
      field_simp [hu_pos.ne']
      ring
    rw [heq, sub_nonneg, div_le_iff₀ hu_pos] at hnn
    linarith

end Helpers

/-! ### 2. Hessian Norm Bound and Hessian Lipschitz Bound -/

section HessianBounds

/-- Constant `a₂(c) = √(2 / π) c^{-1/2}` in the uniform Hessian bound. -/
def gaussianSmoothBoundTwo (c : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * c ^ (-(1 / 2 : ℝ))

theorem gaussianSmoothBoundTwo_def (c : ℝ) :
    gaussianSmoothBoundTwo c = Real.sqrt (2 / Real.pi) * c ^ (-(1 / 2 : ℝ)) := by rfl

theorem gaussianSmoothBoundTwo_nonneg {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ gaussianSmoothBoundTwo c := by
  rw [gaussianSmoothBoundTwo_def]
  positivity

/-- Uniform Hessian operator norm bound:
`‖D²ψ(x)‖_op ≤ a₂(c) = √(2 / π) c^{-1/2}` whenever `S ≻ 0`, `c I_d ⪯ S`, `c > 0`, and
`h` is `1`-Lipschitz. -/
theorem norm_fderiv_fderiv_gaussianSmoothTarget_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) x‖ ≤ gaussianSmoothBoundTwo c := by
  refine opNorm_fderiv_two_le_of_apply (gaussianSmoothBoundTwo_nonneg hc.le) fun u v ↦ ?_
  have hsymm_D2 : fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) x u v =
      fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) x v u :=
    ((contDiff_gaussianSmoothTarget hS hh).contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  rw [hsymm_D2]
  let φ : ℝ → ℝ := fun t ↦ fderiv ℝ (gaussianSmoothTarget S h) (x + t • v) u
  have hD2 : HasFDerivAt (fderiv ℝ (gaussianSmoothTarget S h))
      (fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) x) x :=
    (((contDiff_gaussianSmoothTarget hS hh).contDiffAt.fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hφ : HasDerivAt φ (fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) x v u) 0 := by
    have hev : HasFDerivAt (fun y ↦ fderiv ℝ (gaussianSmoothTarget S h) y u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp
          (fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hD2
    exact (by simpa using hev : HasFDerivAt _ _ (x + (0 : ℝ) • v)).comp_hasDerivAt 0 hline
  have htend := hφ.tendsto_slope_zero_right.abs
  have hw_mean : ∫ g, |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ| ∂(ProbabilityTheory.multivariateGaussian 0 S) ≤
      gaussianSmoothBoundTwo c * ‖u‖ := by
    let w := S⁻¹.toEuclideanLin u
    have hlaw : (ProbabilityTheory.multivariateGaussian 0 S).map (fun g ↦ ⟪w, g⟫_ℝ) =
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal ⟪w, S.toEuclideanLin w⟫_ℝ) :=
      map_inner_multivariateGaussian_zero hS.posSemidef w
    have heq_g : (fun g : EuclideanSpace ℝ (Fin d) ↦ |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ|) =
        fun g ↦ |⟪w, g⟫_ℝ| := by
      ext g
      rw [Matrix.inner_toEuclideanLin_comm hS.inv.isHermitian u g]
    have hm_int : ∫ g, |⟪w, g⟫_ℝ| ∂(ProbabilityTheory.multivariateGaussian 0 S) =
        ∫ y : ℝ, |y| ∂ProbabilityTheory.gaussianReal 0
          (Real.toNNReal ⟪w, S.toEuclideanLin w⟫_ℝ) := by
      have hmeas_w : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪w, g⟫_ℝ) :=
        (continuous_const.inner
          (continuous_id : Continuous fun g : EuclideanSpace ℝ (Fin d) ↦ g)).measurable
      have him := integral_map (f := fun y : ℝ ↦ |y|) hmeas_w.aemeasurable
        (continuous_abs (G := ℝ)).aestronglyMeasurable
        (μ := ProbabilityTheory.multivariateGaussian 0 S)
      rw [hlaw] at him
      exact him.symm
    have hvar : ⟪w, S.toEuclideanLin w⟫_ℝ = ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ := by
      dsimp only [w]
      rw [toEuclideanLin_mul_inv_self hS u, real_inner_comm]
    rw [heq_g, hm_int, TauCeti.Probability.integral_abs_gaussianReal,
      Real.coe_toNNReal _ (inner_posSemidef_nonneg hS.posSemidef w), hvar]
    have hin_le := inner_inv_toEuclideanLin_le_of_smul_one_le hc hlo u
    calc Real.sqrt (2 * ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ / Real.pi)
        ≤ Real.sqrt (2 * (c⁻¹ * ‖u‖ ^ 2) / Real.pi) := by
          refine Real.sqrt_le_sqrt ?_
          gcongr
      _ = Real.sqrt (2 / Real.pi * c⁻¹ * ‖u‖ ^ 2) := by congr 1; ring
      _ = Real.sqrt (2 / Real.pi) * Real.sqrt c⁻¹ * ‖u‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (norm_nonneg u)]
      _ = gaussianSmoothBoundTwo c * ‖u‖ := by
          rw [gaussianSmoothBoundTwo_def, Real.sqrt_eq_rpow c⁻¹, Real.inv_rpow hc.le,
            ← Real.rpow_neg hc.le]
  have hslope_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      |t⁻¹ • (φ (0 + t) - φ 0)| ≤ gaussianSmoothBoundTwo c * ‖u‖ * ‖v‖ := by
    intro t ht
    rw [mem_Ioi] at ht
    rw [zero_add, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    have hsub : φ t - φ 0 = ∫ g, (h (x + t • v + g) - h (x + g)) *
        ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ ∂(ProbabilityTheory.multivariateGaussian 0 S) := by
      dsimp only [φ]
      rw [zero_smul, add_zero, fderiv_gaussianSmoothTarget_apply hS hh (x + t • v) u,
        fderiv_gaussianSmoothTarget_apply hS hh x u,
        ← integral_sub (integrable_comp_mul_inner_inv (S := S) hh (x + t • v) u)
          (integrable_comp_mul_inner_inv (S := S) hh x u)]
      refine integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    have hint_diff : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
        (h (x + t • v + g) - h (x + g)) * ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ)
        (ProbabilityTheory.multivariateGaussian 0 S) := by
      have h1 := (integrable_comp_mul_inner_inv (S := S) hh (x + t • v) u).sub
        (integrable_comp_mul_inner_inv (S := S) hh x u)
      have h2 : (fun g : EuclideanSpace ℝ (Fin d) ↦
            (h (x + t • v + g) - h (x + g)) * ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ) =
          (fun g ↦ h (x + t • v + g) * ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ) -
            (fun g ↦ h (x + g) * ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ) := by
        ext g; simp only [Pi.sub_apply, sub_mul]
      rwa [h2]
    have hint_abs : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
        |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ|) (ProbabilityTheory.multivariateGaussian 0 S) := by
      refine ((integrable_norm_pow_multivariateGaussian S 1).const_mul (‖S⁻¹‖ * ‖u‖)).mono'
        (((continuous_const.inner
          (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous).abs).aestronglyMeasurable)
        (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, pow_one]
      calc |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ| ≤ ‖u‖ * ‖S⁻¹.toEuclideanLin g‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖S⁻¹‖ * ‖g‖) := mul_le_mul_of_nonneg_left (by
            simpa [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] using
              (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).le_opNorm g) (norm_nonneg _)
        _ = ‖S⁻¹‖ * ‖u‖ * ‖g‖ := by ring
    have hdiff_le : |φ t - φ 0| ≤
        (t * ‖v‖) * ∫ g, |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ|
          ∂(ProbabilityTheory.multivariateGaussian 0 S) := by
      rw [hsub]
      calc |∫ g, (h (x + t • v + g) - h (x + g)) * ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ
              ∂(ProbabilityTheory.multivariateGaussian 0 S)|
          ≤ ∫ g, |(h (x + t • v + g) - h (x + g)) * ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ|
              ∂(ProbabilityTheory.multivariateGaussian 0 S) := abs_integral_le_integral_abs
        _ ≤ ∫ g, (t * ‖v‖) * |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ|
              ∂(ProbabilityTheory.multivariateGaussian 0 S) := by
            refine integral_mono hint_diff.abs (hint_abs.const_mul (t * ‖v‖)) fun g ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have h1 := hh.dist_le_mul (x + t • v + g) (x + g)
            simpa [Real.dist_eq, dist_eq_norm, add_assoc, add_sub_add_left_eq_sub,
              add_sub_add_right_eq_sub, norm_smul, abs_of_pos ht] using h1
        _ = (t * ‖v‖) * ∫ g, |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ|
              ∂(ProbabilityTheory.multivariateGaussian 0 S) := integral_const_mul _ _
    have h1 : t⁻¹ * |φ t - φ 0| ≤ ‖v‖ * ∫ g, |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ|
        ∂(ProbabilityTheory.multivariateGaussian 0 S) := by
      calc t⁻¹ * |φ t - φ 0|
          ≤ t⁻¹ * ((t * ‖v‖) * ∫ g, |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ|
              ∂(ProbabilityTheory.multivariateGaussian 0 S)) :=
            mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr ht.le)
        _ = ‖v‖ * ∫ g, |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ|
              ∂(ProbabilityTheory.multivariateGaussian 0 S) := by field_simp [ht.ne']
    exact h1.trans (by
      calc ‖v‖ * ∫ g, |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ|
              ∂(ProbabilityTheory.multivariateGaussian 0 S)
          ≤ ‖v‖ * (gaussianSmoothBoundTwo c * ‖u‖) :=
            mul_le_mul_of_nonneg_left hw_mean (norm_nonneg v)
        _ = gaussianSmoothBoundTwo c * ‖u‖ * ‖v‖ := by ring)
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hslope_le)

/-- Matrix operator-norm form of the uniform Hessian bound: `‖∇²ψ(x)‖_op ≤ a₂(c)`. -/
theorem opNorm_hessianMatrix_gaussianSmoothTarget_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖hessianMatrix (gaussianSmoothTarget S h) x‖ ≤ gaussianSmoothBoundTwo c :=
  (opNorm_hessianMatrix_le_opNorm_fderiv_fderiv _ _).trans
    (norm_fderiv_fderiv_gaussianSmoothTarget_le hc hS hlo hh x)

/-- Constant `a₃(c) = √2 c⁻¹` in the Hessian Lipschitz bound. -/
def gaussianSmoothBoundThree (c : ℝ) : ℝ :=
  Real.sqrt 2 * c⁻¹

theorem gaussianSmoothBoundThree_def (c : ℝ) :
    gaussianSmoothBoundThree c = Real.sqrt 2 * c⁻¹ := by rfl

theorem gaussianSmoothBoundThree_nonneg {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ gaussianSmoothBoundThree c := by
  rw [gaussianSmoothBoundThree_def]
  positivity

/-- Hessian Lipschitz bound:
`‖D²ψ(x) - D²ψ(y)‖_op ≤ a₃(c) ‖x - y‖ = √2 c⁻¹ ‖x - y‖` whenever `S ≻ 0`, `c I_d ⪯ S`,
`c > 0`, and `h` is `1`-Lipschitz. -/
theorem norm_fderiv_fderiv_gaussianSmoothTarget_sub_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) x -
        fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) y‖ ≤
      gaussianSmoothBoundThree c * ‖x - y‖ := by
  refine opNorm_fderiv_two_le_of_apply
    (mul_nonneg (gaussianSmoothBoundThree_nonneg hc.le) (norm_nonneg (x - y))) fun u v ↦ ?_
  let μ := ProbabilityTheory.multivariateGaussian 0 S
  let Q : EuclideanSpace ℝ (Fin d) → ℝ := fun g ↦
    ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin g⟫_ℝ - ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ
  have hQ_int2 : Integrable (fun g ↦ Q g ^ 2) μ := by
    have hdom : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
        (‖S⁻¹‖ * ‖u‖ * (‖S⁻¹‖ * ‖v‖) * ‖g‖ ^ 2 + |⟪u, S⁻¹.toEuclideanLin v⟫_ℝ|) ^ 2) μ := by
      have : (fun g : EuclideanSpace ℝ (Fin d) ↦
          (‖S⁻¹‖ * ‖u‖ * (‖S⁻¹‖ * ‖v‖) * ‖g‖ ^ 2 + |⟪u, S⁻¹.toEuclideanLin v⟫_ℝ|) ^ 2) =
          fun g ↦ (‖S⁻¹‖ * ‖u‖ * (‖S⁻¹‖ * ‖v‖)) ^ 2 * ‖g‖ ^ 4 +
            (2 * (‖S⁻¹‖ * ‖u‖ * (‖S⁻¹‖ * ‖v‖)) * |⟪u, S⁻¹.toEuclideanLin v⟫_ℝ|) * ‖g‖ ^ 2 +
            |⟪u, S⁻¹.toEuclideanLin v⟫_ℝ| ^ 2 := by ext g; ring
      rw [this]
      exact (((integrable_norm_pow_multivariateGaussian S 4).const_mul _).add
        ((integrable_norm_pow_multivariateGaussian S 2).const_mul _)).add (integrable_const _)
    refine hdom.mono' ((by fun_prop : Continuous fun g ↦ Q g ^ 2).aestronglyMeasurable)
      (ae_of_all _ fun g ↦ ?_)
    have hin (w : EuclideanSpace ℝ (Fin d)) :
        |⟪w, S⁻¹.toEuclideanLin g⟫_ℝ| ≤ ‖S⁻¹‖ * ‖w‖ * ‖g‖ := by
      calc |⟪w, S⁻¹.toEuclideanLin g⟫_ℝ| ≤ ‖w‖ * ‖S⁻¹.toEuclideanLin g‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖w‖ * (‖S⁻¹‖ * ‖g‖) := mul_le_mul_of_nonneg_left (by
            simpa [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] using
              (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).le_opNorm g) (norm_nonneg _)
        _ = ‖S⁻¹‖ * ‖w‖ * ‖g‖ := by ring
    have hQ_le : |Q g| ≤ ‖S⁻¹‖ * ‖u‖ * (‖S⁻¹‖ * ‖v‖) * ‖g‖ ^ 2 +
        |⟪u, S⁻¹.toEuclideanLin v⟫_ℝ| := by
      dsimp only [Q]
      calc |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin g⟫_ℝ -
              ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ|
          ≤ |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin g⟫_ℝ| +
              |⟪u, S⁻¹.toEuclideanLin v⟫_ℝ| := abs_sub _ _
        _ = |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ| * |⟪v, S⁻¹.toEuclideanLin g⟫_ℝ| +
              |⟪u, S⁻¹.toEuclideanLin v⟫_ℝ| := by rw [abs_mul]
        _ ≤ (‖S⁻¹‖ * ‖u‖ * ‖g‖) * (‖S⁻¹‖ * ‖v‖ * ‖g‖) +
              |⟪u, S⁻¹.toEuclideanLin v⟫_ℝ| :=
            add_le_add (mul_le_mul (hin u) (hin v) (abs_nonneg _) (by positivity)) le_rfl
        _ = ‖S⁻¹‖ * ‖u‖ * (‖S⁻¹‖ * ‖v‖) * ‖g‖ ^ 2 + |⟪u, S⁻¹.toEuclideanLin v⟫_ℝ| := by ring
    rw [Real.norm_eq_abs, abs_sq]
    exact sq_le_sq' (abs_le.mp hQ_le).1 (abs_le.mp hQ_le).2
  have hQ_int1 : Integrable (fun g ↦ |Q g|) μ := by
    refine ((integrable_const (1 : ℝ)).add hQ_int2).mono'
      ((by fun_prop : Continuous fun g ↦ |Q g|).aestronglyMeasurable) (ae_of_all _ fun g ↦ ?_)
    simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|Q g| - 1), sq_abs (Q g)]
  have h_prod_int (z : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun g ↦ h (z + g) * Q g) μ := by
    have hdom : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
        ((|h z| ^ 2 + ‖g‖ ^ 2) + Q g ^ 2)) μ :=
      ((integrable_const (|h z| ^ 2)).add
        (integrable_norm_pow_multivariateGaussian S 2)).add hQ_int2
    have hm : AEStronglyMeasurable (fun g ↦ h (z + g) * Q g) μ :=
      ((hh.continuous.comp (continuous_const_add z)).mul (by fun_prop)).aestronglyMeasurable
    refine hdom.mono' hm (ae_of_all _ fun g ↦ ?_)
    have h0 : |h (z + g) - h z| ≤ ‖g‖ := by
      simpa [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] using hh.dist_le_mul (z + g) z
    have hhz : |h (z + g)| ≤ |h z| + ‖g‖ := by
      have h1 : |h (z + g)| ≤ |h z| + |h (z + g) - h z| := by
        have : h (z + g) = h z + (h (z + g) - h z) := by ring
        exact (congrArg abs this).le.trans (abs_add_le _ _)
      linarith
    have hab : |h (z + g)| * |Q g| ≤ (|h z| + ‖g‖) * |Q g| :=
      mul_le_mul_of_nonneg_right hhz (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [hab, sq_nonneg (|h z| - |Q g| / 2), sq_nonneg (‖g‖ - |Q g| / 2),
      abs_nonneg (Q g), sq_abs (Q g)]
  have hdiff_eq : (fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) x -
        fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) y) u v =
      ∫ g, (h (x + g) - h (y + g)) * Q g ∂μ := by
    change fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) x u v -
        fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) y u v = _
    rw [fderiv_fderiv_gaussianSmoothTarget_apply hS hh x u v,
      fderiv_fderiv_gaussianSmoothTarget_apply hS hh y u v,
      ← integral_sub (h_prod_int x) (h_prod_int y)]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only [Q]
    ring
  have hsub_int : Integrable (fun g ↦ (h (x + g) - h (y + g)) * Q g) μ := by
    have h1 := (h_prod_int x).sub (h_prod_int y)
    have h2 : (fun g ↦ (h (x + g) - h (y + g)) * Q g) =
        (fun g ↦ h (x + g) * Q g) - (fun g ↦ h (y + g) * Q g) := by
      ext g; simp only [Pi.sub_apply, sub_mul]
    rwa [h2]
  have hcs : (∫ g, |Q g| ∂μ) ^ 2 ≤ ∫ g, Q g ^ 2 ∂μ := by
    let m := ∫ g, |Q g| ∂μ
    have hnn : 0 ≤ ∫ g, (|Q g| - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ g, (|Q g| - m) ^ 2 ∂μ = (∫ g, Q g ^ 2 ∂μ) - m ^ 2 := by
      have hexp_pt : (fun g ↦ (|Q g| - m) ^ 2) = fun g ↦ Q g ^ 2 - 2 * m * |Q g| + m ^ 2 := by
        ext g; rw [sub_sq, sq_abs]; ring
      rw [hexp_pt]
      rw [integral_add (f := fun g ↦ Q g ^ 2 - 2 * m * |Q g|) (g := fun _ ↦ m ^ 2)
        (hQ_int2.sub (hQ_int1.const_mul (2 * m))) (integrable_const (m ^ 2))]
      rw [integral_sub (f := fun g ↦ Q g ^ 2) (g := fun g ↦ 2 * m * |Q g|)
        hQ_int2 (hQ_int1.const_mul (2 * m))]
      rw [integral_const_mul, integral_const, probReal_univ, one_smul]
      dsimp only [m]
      ring
    linarith
  have hQ2_le : ∫ g, Q g ^ 2 ∂μ ≤ (gaussianSmoothBoundThree c * ‖u‖ * ‖v‖) ^ 2 := by
    rw [show ∫ g, Q g ^ 2 ∂μ = ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ +
        ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ ^ 2 from integral_sq_gaussianScore hS u v]
    have hu_le := inner_inv_toEuclideanLin_le_of_smul_one_le hc hlo u
    have hv_le := inner_inv_toEuclideanLin_le_of_smul_one_le hc hlo v
    have huv_le := inner_inv_sq_le_mul hS u v
    have h_two : ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ +
        ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ ^ 2 ≤
        2 * (⟪u, S⁻¹.toEuclideanLin u⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ) := by linarith
    have hu_nn : 0 ≤ ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ := inner_posSemidef_nonneg hS.inv.posSemidef u
    have hv_nn : 0 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ := inner_posSemidef_nonneg hS.inv.posSemidef v
    calc ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ +
            ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ ^ 2
        ≤ 2 * (⟪u, S⁻¹.toEuclideanLin u⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ) := h_two
      _ ≤ 2 * ((c⁻¹ * ‖u‖ ^ 2) * (c⁻¹ * ‖v‖ ^ 2)) := by
          gcongr
      _ = (Real.sqrt 2 * c⁻¹ * ‖u‖ * ‖v‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
          ring
  have hQ1_le : ∫ g, |Q g| ∂μ ≤ gaussianSmoothBoundThree c * ‖u‖ * ‖v‖ :=
    Real.le_sqrt_of_sq_le (hcs.trans hQ2_le) |>.trans_eq
      (Real.sqrt_sq (mul_nonneg (mul_nonneg (gaussianSmoothBoundThree_nonneg hc.le)
        (norm_nonneg u)) (norm_nonneg v)))
  rw [hdiff_eq]
  calc |∫ g, (h (x + g) - h (y + g)) * Q g ∂μ|
      ≤ ∫ g, |(h (x + g) - h (y + g)) * Q g| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ g, ‖x - y‖ * |Q g| ∂μ := by
        refine integral_mono hsub_int.abs (hQ_int1.const_mul ‖x - y‖) fun g ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        simpa [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub] using
          hh.dist_le_mul (x + g) (y + g)
    _ = ‖x - y‖ * ∫ g, |Q g| ∂μ := integral_const_mul _ _
    _ ≤ ‖x - y‖ * (gaussianSmoothBoundThree c * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hQ1_le (norm_nonneg _)
    _ = gaussianSmoothBoundThree c * ‖x - y‖ * ‖u‖ * ‖v‖ := by ring

/-- Matrix operator-norm form of the Hessian Lipschitz bound:
`‖∇²ψ(x) - ∇²ψ(y)‖_op ≤ a₃(c) ‖x - y‖`. -/
theorem opNorm_hessianMatrix_gaussianSmoothTarget_sub_le {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hessianMatrix (gaussianSmoothTarget S h) x -
        hessianMatrix (gaussianSmoothTarget S h) y‖ ≤
      gaussianSmoothBoundThree c * ‖x - y‖ :=
  (opNorm_hessianMatrix_sub_le_opNorm_fderiv_fderiv _ _ _).trans
    (norm_fderiv_fderiv_gaussianSmoothTarget_sub_le hc hS hlo hh x y)

end HessianBounds

/-! ### 3. Second-Order Taylor Remainder Bound -/

section TaylorRemainder

/-- Second-order Taylor remainder bound:
`|ψ(x + u) - ψ(x) - Dψ(x)(u) - (1 / 2) D²ψ(x)(u, u)| ≤ (a₃(c) / 6) ‖u‖ ^ 3`. -/
theorem abs_taylor_gaussianSmoothTarget_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h)
    (x u : EuclideanSpace ℝ (Fin d)) :
    |gaussianSmoothTarget S h (x + u) - gaussianSmoothTarget S h x -
        fderiv ℝ (gaussianSmoothTarget S h) x u -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) x u u| ≤
      gaussianSmoothBoundThree c / 6 * ‖u‖ ^ 3 := by
  let ψ := gaussianSmoothTarget S h
  have hψ_c2 : ContDiff ℝ 2 ψ := contDiff_gaussianSmoothTarget hS hh
  have htay := Convex.taylorRemainder_eq_integral_fderiv_fderiv
    (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) isOpen_univ hψ_c2.contDiffOn
    (x := x + u) (y := x) (Set.subset_univ _)
  rw [Convex.taylorRemainder_def, add_sub_cancel_left] at htay
  simp only [smul_eq_mul] at htay
  have hint_half : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - s) s := by
      intro s _
      have hfn : (fun t : ℝ ↦ t - t ^ 2 / 2) = id - fun t : ℝ ↦ t ^ 2 / 2 := rfl
      rw [hfn]
      exact ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv
        (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    norm_num
  have hquad_int : (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ψ) x u u =
      ∫ s in (0 : ℝ)..1, (1 - s) * fderiv ℝ (fderiv ℝ ψ) x u u := by
    rw [intervalIntegral.integral_mul_const, hint_half]
  have hcont_left : Continuous fun s : ℝ ↦
      (1 - s) * fderiv ℝ (fderiv ℝ ψ) (x + s • u) u u := by
    have hcont2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
      ((hψ_c2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
    exact (continuous_const.sub continuous_id).mul
      ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) u).continuous.comp
          (hcont2.comp (continuous_const.add (continuous_id.smul continuous_const)))))
  have hcont_right : Continuous fun s : ℝ ↦ (1 - s) * fderiv ℝ (fderiv ℝ ψ) x u u :=
    (continuous_const.sub continuous_id).mul continuous_const
  have hdiff_int : ψ (x + u) - ψ x - fderiv ℝ ψ x u -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ψ) x u u =
      ∫ s in (0 : ℝ)..1,
        (1 - s) * (fderiv ℝ (fderiv ℝ ψ) (x + s • u) u u - fderiv ℝ (fderiv ℝ ψ) x u u) := by
    rw [htay, hquad_int, ← intervalIntegral.integral_sub
      (hcont_left.intervalIntegrable 0 1) (hcont_right.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  have hbound_s : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - s) * (fderiv ℝ (fderiv ℝ ψ) (x + s • u) u u - fderiv ℝ (fderiv ℝ ψ) x u u)‖ ≤
        (1 - s) * s * (gaussianSmoothBoundThree c * ‖u‖ ^ 3) := by
    intro s hs
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1s]
    have hsub_eq : fderiv ℝ (fderiv ℝ ψ) (x + s • u) u u - fderiv ℝ (fderiv ℝ ψ) x u u =
        (fderiv ℝ (fderiv ℝ ψ) (x + s • u) - fderiv ℝ (fderiv ℝ ψ) x) u u := rfl
    have hlip := norm_fderiv_fderiv_gaussianSmoothTarget_sub_le hc hS hlo hh (x + s • u) x
    have h_op : |(fderiv ℝ (fderiv ℝ ψ) (x + s • u) - fderiv ℝ (fderiv ℝ ψ) x) u u| ≤
        gaussianSmoothBoundThree c * ‖(x + s • u) - x‖ * ‖u‖ * ‖u‖ := by
      calc |(fderiv ℝ (fderiv ℝ ψ) (x + s • u) - fderiv ℝ (fderiv ℝ ψ) x) u u|
          ≤ ‖(fderiv ℝ (fderiv ℝ ψ) (x + s • u) - fderiv ℝ (fderiv ℝ ψ) x) u‖ * ‖u‖ := by
            simpa only [Real.norm_eq_abs] using
              ((fderiv ℝ (fderiv ℝ ψ) (x + s • u) - fderiv ℝ (fderiv ℝ ψ) x) u).le_opNorm u
        _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) (x + s • u) - fderiv ℝ (fderiv ℝ ψ) x‖ * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              ((fderiv ℝ (fderiv ℝ ψ) (x + s • u) - fderiv ℝ (fderiv ℝ ψ) x).le_opNorm u)
              (norm_nonneg u)
        _ ≤ (gaussianSmoothBoundThree c * ‖(x + s • u) - x‖ * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlip (norm_nonneg u)) (norm_nonneg u)
        _ = gaussianSmoothBoundThree c * ‖(x + s • u) - x‖ * ‖u‖ * ‖u‖ := by ring
    have hsu : ‖(x + s • u) - x‖ = s * ‖u‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
    rw [hsub_eq]
    calc (1 - s) * |(fderiv ℝ (fderiv ℝ ψ) (x + s • u) - fderiv ℝ (fderiv ℝ ψ) x) u u|
        ≤ (1 - s) * (gaussianSmoothBoundThree c * ‖(x + s • u) - x‖ * ‖u‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left h_op h1s
      _ = (1 - s) * s * (gaussianSmoothBoundThree c * ‖u‖ ^ 3) := by rw [hsu]; ring
  have hint_ss : ∫ s in (0 : ℝ)..1, (1 - s) * s = 1 / 6 := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t ^ 3 / 3) ((1 - s) * s) s := by
      intro s _
      have hfn : (fun t : ℝ ↦ t ^ 2 / 2 - t ^ 3 / 3) =
          (fun t : ℝ ↦ t ^ 2 / 2) - fun t : ℝ ↦ t ^ 3 / 3 := rfl
      rw [hfn]
      exact (((hasDerivAt_pow 2 s).div_const 2).sub
        ((hasDerivAt_pow 3 s).div_const 3)).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub continuous_id).mul continuous_id).intervalIntegrable 0 1)]
    norm_num
  rw [hdiff_int]
  calc |∫ s in (0 : ℝ)..1,
          (1 - s) * (fderiv ℝ (fderiv ℝ ψ) (x + s • u) u u - fderiv ℝ (fderiv ℝ ψ) x u u)|
      ≤ ∫ s in (0 : ℝ)..1, (1 - s) * s * (gaussianSmoothBoundThree c * ‖u‖ ^ 3) := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Eventually.of_forall hbound_s)
            (((continuous_const.sub continuous_id).mul continuous_id |>.mul
              continuous_const).intervalIntegrable 0 1)
    _ = (∫ s in (0 : ℝ)..1, (1 - s) * s) * (gaussianSmoothBoundThree c * ‖u‖ ^ 3) :=
        intervalIntegral.integral_mul_const _ _
    _ = gaussianSmoothBoundThree c / 6 * ‖u‖ ^ 3 := by rw [hint_ss]; ring

end TaylorRemainder

end Papers.arxiv_2609_39144
