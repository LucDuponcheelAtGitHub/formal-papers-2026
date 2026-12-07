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

public import Papers.arxiv_2609_39144.Metrics
public import Papers.arxiv_2609_39144.Setup

import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.UnitarilyInvariantNorm
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Perturbation of Centered Gaussian Laws (`arxiv-2609.39144`)

Formalization of Lemma `lem:gaussian-cov` in Appendix F (`\label{app:smoothing}`,
`main.tex` L1352--1396) of Junghoon Seo, *Sharp Stationary Gaussian Approximation for
Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- `hasFiniteMoment_of_isGaussian`: every Gaussian measure on a real normed space has finite first
  moment (`TauCeti.HasFiniteMoment 1 μ`).
- `wOne_multivariateGaussian_le` (`lem:gaussian-cov`):
  `W_1(𝒩(0, S₁), 𝒩(0, S₂)) ≤ ‖S₁ - S₂‖_F / (2 √λ)` whenever `S₁, S₂ ≻ 0` and
  `S₁, S₂ ⪰ λ I_d` with `λ > 0`.

## Source correspondence

- Appendix F (`app:smoothing`, `main.tex` L1352--1396): `lem:gaussian-cov` (`L1353`, proof at
  `L1354--1396`), formalized in `wOne_multivariateGaussian_le`.

## Formalization Notes

None. All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_39144

/-- Every Gaussian measure on a real normed space has finite first moment
(`TauCeti.HasFiniteMoment 1 μ`). -/
theorem hasFiniteMoment_of_isGaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsGaussian μ] : TauCeti.HasFiniteMoment 1 μ := by
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, ?_⟩
  refine (memLp_congr_eNorm (by fun_prop) (by fun_prop) (.of_forall fun y ↦ ?_)).2
    (IsGaussian.memLp_id μ 1 (by simp))
  simp [eDist_eq_eNorm_sub]

private lemma smul_one_le_cfc_sqrt {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hS : S.PosSemidef) (hlo : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S) :
    Real.sqrt lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ CFC.sqrt S := by
  have hR_psd : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hR_herm := hR_psd.isHermitian
  have h1_herm : (Real.sqrt lam • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have h1S_herm : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  by_cases hd : d = 0
  · subst hd
    have heq1 : Real.sqrt lam • (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := Subsingleton.elim _ _
    have heq2 : CFC.sqrt S = 0 := Subsingleton.elim _ _
    rw [heq1, heq2]
  · have : NeZero d := ⟨hd⟩
    obtain ⟨i, hi⟩ := hR_herm.isLeast_range_eigenvalues_minEigenvalue.1
    let v := hR_herm.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hR_herm.eigenvectorBasis.norm_eq_one i
    have hev : (CFC.sqrt S).toEuclideanLin v = hR_herm.minEigenvalue • v := by
      rw [← hi]
      exact Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hR_herm i
    have hμ_nn : 0 ≤ hR_herm.minEigenvalue := by
      have h0 : 0 ≤ ⟪v, (CFC.sqrt S).toEuclideanLin v⟫_ℝ := by
        rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
        simpa only [star_trivial] using hR_psd.dotProduct_mulVec_nonneg v.ofLp
      rw [hev, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one] at h0
      exact h0
    have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
    have hSv : S.toEuclideanLin v = (hR_herm.minEigenvalue ^ 2) • v := by
      have hlin : S.toEuclideanLin v =
          (CFC.sqrt S).toEuclideanLin ((CFC.sqrt S).toEuclideanLin v) := by
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
        exact congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.toEuclideanLin v) hRR.symm
      rw [hlin, hev, map_smul, hev, smul_smul, sq]
    have hlo_v := (Matrix.le_iff_forall_inner_toEuclideanLin_le h1S_herm hS.isHermitian).mp hlo v
    have h1v : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = lam • v := by
      simp [Matrix.toEuclideanLin]
    rw [h1v, hSv, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm,
      one_pow, mul_one, mul_one] at hlo_v
    have hsqrt_le : Real.sqrt lam ≤ hR_herm.minEigenvalue := by
      calc Real.sqrt lam ≤ Real.sqrt (hR_herm.minEigenvalue ^ 2) := Real.sqrt_le_sqrt hlo_v
        _ = hR_herm.minEigenvalue := Real.sqrt_sq hμ_nn
    rw [Matrix.le_iff_forall_inner_toEuclideanLin_le h1_herm hR_herm]
    intro x
    have h1x : ⟪x, (Real.sqrt lam • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x⟫_ℝ =
        Real.sqrt lam * ‖x‖ ^ 2 := by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right,
        show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x by simp [Matrix.toEuclideanLin],
        real_inner_self_eq_norm_sq]
    have hmin_x := hR_herm.minEigenvalue_mul_norm_sq_le_re_inner x
    rw [h1x]
    exact (mul_le_mul_of_nonneg_right hsqrt_le (sq_nonneg ‖x‖)).trans hmin_x

private lemma frobNorm_cfc_sqrt_sub_le {d : ℕ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hlo₁ : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S₁)
    (hlo₂ : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S₂) :
    frobNorm (CFC.sqrt S₁ - CFC.sqrt S₂) ≤ frobNorm (S₁ - S₂) / (2 * Real.sqrt lam) := by
  let R₁ := CFC.sqrt S₁
  let R₂ := CFC.sqrt S₂
  let Δ := R₁ - R₂
  have hS₁_eq : R₁ * R₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hS₂_eq : R₂ * R₂ = S₂ := CFC.sqrt_mul_sqrt_self S₂ hS₂.posSemidef.nonneg
  have hsylv : S₁ - S₂ = R₁ * Δ + Δ * R₂ := by
    dsimp only [Δ]
    rw [Matrix.mul_sub, Matrix.sub_mul, hS₁_eq, hS₂_eq]
    abel
  have hloR₁ : (R₁ - Real.sqrt lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.le_iff.mp (smul_one_le_cfc_sqrt hS₁.posSemidef hlo₁)
  have hloR₂ : (R₂ - Real.sqrt lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.le_iff.mp (smul_one_le_cfc_sqrt hS₂.posSemidef hlo₂)
  have hΔΔT : (Δ * Δᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Δ
  have hΔTΔ : (Δᵀ * Δ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Δ
  have htr₁ : Real.sqrt lam * (Δ * Δᵀ).trace ≤ (R₁ * (Δ * Δᵀ)).trace := by
    have hnn := hloR₁.trace_mul_nonneg hΔΔT
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg] at hnn
    exact hnn
  have htr₂ : Real.sqrt lam * (Δᵀ * Δ).trace ≤ (R₂ * (Δᵀ * Δ)).trace := by
    have hnn := hloR₂.trace_mul_nonneg hΔTΔ
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg] at hnn
    exact hnn
  have hfrob_sq₁ : (Δ * Δᵀ).trace = frobNorm Δ ^ 2 := by
    rw [frobNorm_eq_sqrt_sum_sq, Real.sq_sqrt (by positivity), Matrix.trace]
    simp [Matrix.diag, Matrix.mul_apply, sq]
  have hfrob_sq₂ : (Δᵀ * Δ).trace = frobNorm Δ ^ 2 := by
    rw [← Matrix.trace_mul_comm Δ Δᵀ]
    exact hfrob_sq₁
  rw [hfrob_sq₁] at htr₁
  rw [hfrob_sq₂] at htr₂
  have htrace_eq : (Δᵀ * (S₁ - S₂)).trace = (R₁ * (Δ * Δᵀ)).trace + (R₂ * (Δᵀ * Δ)).trace := by
    rw [hsylv, Matrix.mul_add, Matrix.trace_add]
    congr 1
    · rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hcs : (Δᵀ * (S₁ - S₂)).trace ≤ frobNorm Δ * frobNorm (S₁ - S₂) := by
    have htr_eq : (Δᵀ * (S₁ - S₂)).trace =
        ∑ i : Fin d, ∑ j : Fin d, Δ i j * (S₁ - S₂) i j := by
      calc (Δᵀ * (S₁ - S₂)).trace
          = ∑ j : Fin d, ∑ i : Fin d, Δ i j * (S₁ - S₂) i j := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ i : Fin d, ∑ j : Fin d, Δ i j * (S₁ - S₂) i j := Finset.sum_comm
    rw [htr_eq, frobNorm_eq_sqrt_sum_sq, frobNorm_eq_sqrt_sum_sq]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p ↦ Δ p.1 p.2) (fun p ↦ (S₁ - S₂) p.1 p.2)
    simp only [Fintype.sum_prod_type] at hsq
    calc ∑ i : Fin d, ∑ j : Fin d, Δ i j * (S₁ - S₂) i j
        ≤ |∑ i : Fin d, ∑ j : Fin d, Δ i j * (S₁ - S₂) i j| := le_abs_self _
      _ = Real.sqrt ((∑ i : Fin d, ∑ j : Fin d, Δ i j * (S₁ - S₂) i j) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ i : Fin d, ∑ j : Fin d, Δ i j ^ 2) *
            (∑ i : Fin d, ∑ j : Fin d, (S₁ - S₂) i j ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ i : Fin d, ∑ j : Fin d, Δ i j ^ 2) *
            Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (S₁ - S₂) i j ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hsq_le : 2 * Real.sqrt lam * frobNorm Δ ^ 2 ≤ frobNorm Δ * frobNorm (S₁ - S₂) := by
    have hlow : 2 * Real.sqrt lam * frobNorm Δ ^ 2 ≤ (Δᵀ * (S₁ - S₂)).trace := by
      rw [htrace_eq]
      linarith [htr₁, htr₂]
    exact hlow.trans hcs
  by_cases hΔ : frobNorm Δ = 0
  · rw [show CFC.sqrt S₁ - CFC.sqrt S₂ = Δ from rfl, hΔ]
    exact div_nonneg (frobNorm_nonneg _) (by positivity)
  · have hΔ_pos : 0 < frobNorm Δ := lt_of_le_of_ne (frobNorm_nonneg Δ) (Ne.symm hΔ)
    have hmul : 2 * Real.sqrt lam * frobNorm Δ ≤ frobNorm (S₁ - S₂) := by
      nlinarith [hΔ_pos, hsq_le]
    rw [le_div_iff₀ (by positivity)]
    linarith

private lemma integral_norm_mulVec_sq_stdGaussian {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ∫ g : EuclideanSpace ℝ (Fin d), ‖M.toEuclideanLin g‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = frobNorm M ^ 2 := by
  have hsq_eq : (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖M.toEuclideanLin g‖ ^ 2) =
      fun g ↦ ∑ i : Fin d, (⟪WithLp.toLp 2 (M i), g⟫_ℝ) ^ 2 := by
    ext g
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.inner_apply]
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, RCLike.inner_apply, mul_comm]
  have hint_i (i : Fin d) :
      Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ (⟪WithLp.toLp 2 (M i), g⟫_ℝ) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        ((2 : ℕ) : ℝ≥0∞) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      IsGaussian.memLp_id _ _ (by simp)
    have h2 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      simpa using hmem.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    refine (h2.const_mul (‖WithLp.toLp 2 (M i)‖ ^ 2)).mono' (by fun_prop)
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    have hcs := abs_real_inner_le_norm (WithLp.toLp 2 (M i)) g
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hcov (i : Fin d) :
      ∫ g : EuclideanSpace ℝ (Fin d), (⟪WithLp.toLp 2 (M i), g⟫_ℝ) ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ∑ j : Fin d, M i j ^ 2 := by
    let w := WithLp.toLp 2 (M i)
    let μ₀ := stdGaussian (EuclideanSpace ℝ (Fin d))
    have hmean : ∫ g : EuclideanSpace ℝ (Fin d), ⟪w, g⟫_ℝ ∂μ₀ = 0 := by
      have hid := (innerSL ℝ w).integral_comp_comm (IsGaussian.integrable_id (μ := μ₀))
      dsimp only [id_eq] at hid
      rw [integral_id_stdGaussian, map_zero] at hid
      simpa [innerSL_apply_apply] using hid
    have hmem_w : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪w, g⟫_ℝ) 2 μ₀ := by
      have hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          ((2 : ℕ) : ℝ≥0∞) μ₀ := IsGaussian.memLp_id μ₀ _ (by simp)
      refine MemLp.of_le_mul hmem (by fun_prop) (ae_of_all _ fun g ↦ ?_) (c := ‖w‖)
      simpa only [Real.norm_eq_abs, id_eq] using abs_real_inner_le_norm w g
    have hcov_eq := TauCeti.Probability.covariance_inner_matrix_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) (Matrix.PosSemidef.one (n := Fin d) (R := ℝ))
      (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) w w
    simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, multivariateGaussian_zero_one] at hcov_eq
    rw [covariance_eq_sub hmem_w hmem_w] at hcov_eq
    simp only [Pi.mul_apply, hmean, mul_zero, sub_zero, Matrix.one_mulVec] at hcov_eq
    have hcov_simp :
        ∫ g : EuclideanSpace ℝ (Fin d), (⟪w, g⟫_ℝ) ^ 2 ∂μ₀ = w.ofLp ⬝ᵥ w.ofLp := by
      simpa only [sq] using hcov_eq
    rw [hcov_simp, dotProduct]
    simp_rw [sq]
    rfl
  rw [hsq_eq, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp_rw [hcov, frobNorm_eq_sqrt_sum_sq]
  rw [Real.sq_sqrt (by positivity)]

/-- Perturbation bound for centered Gaussian laws: for `S₁, S₂ ≻ 0` satisfying `S₁, S₂ ⪰ λ I_d`
with `λ > 0`, `W_1(𝒩(0, S₁), 𝒩(0, S₂)) ≤ ‖S₁ - S₂‖_F / (2 √λ)`. -/
theorem wOne_multivariateGaussian_le {d : ℕ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    {lam : ℝ} (hlam : 0 < lam) (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hlo₁ : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S₁)
    (hlo₂ : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S₂) :
    wOne (ProbabilityTheory.multivariateGaussian 0 S₁)
        (ProbabilityTheory.multivariateGaussian 0 S₂) ≤
      frobNorm (S₁ - S₂) / (2 * Real.sqrt lam) := by
  let μ₀ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let R₁ := CFC.sqrt S₁
  let R₂ := CFC.sqrt S₂
  let T₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) R₁
  let T₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) R₂
  have hlaw₁ : ProbabilityTheory.multivariateGaussian 0 S₁ = μ₀.map T₁ :=
    TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S₁
  have hlaw₂ : ProbabilityTheory.multivariateGaussian 0 S₂ = μ₀.map T₂ :=
    TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S₂
  have hmom₁ : TauCeti.HasFiniteMoment 1 (μ₀.map T₁) := by
    rw [← hlaw₁]
    exact hasFiniteMoment_of_isGaussian _
  have hmom₂ : TauCeti.HasFiniteMoment 1 (μ₀.map T₂) := by
    rw [← hlaw₂]
    exact hasFiniteMoment_of_isGaussian _
  have hdiff_int : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖T₁ g - T₂ g‖) μ₀ := by
    have h1 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖) μ₀ :=
      (IsGaussian.integrable_id (μ := μ₀)).norm
    refine (h1.const_mul ‖T₁ - T₂‖).mono' (by fun_prop) (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (T₁ - T₂).le_opNorm g
  have hw_le : wOne (ProbabilityTheory.multivariateGaussian 0 S₁)
      (ProbabilityTheory.multivariateGaussian 0 S₂) ≤
      ∫ g : EuclideanSpace ℝ (Fin d), ‖(R₁ - R₂).toEuclideanLin g‖ ∂μ₀ := by
    rw [hlaw₁, hlaw₂]
    refine (wOne_le_integral_norm_sub T₁.continuous.measurable.aemeasurable
      T₂.continuous.measurable.aemeasurable hmom₁ hmom₂ hdiff_int).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    simp [T₁, T₂, Matrix.toEuclideanCLM_apply, map_sub]
  have hjensen : (∫ g : EuclideanSpace ℝ (Fin d), ‖(R₁ - R₂).toEuclideanLin g‖ ∂μ₀) ^ 2 ≤
      ∫ g : EuclideanSpace ℝ (Fin d), ‖(R₁ - R₂).toEuclideanLin g‖ ^ 2 ∂μ₀ := by
    let m := ∫ g : EuclideanSpace ℝ (Fin d), ‖(R₁ - R₂).toEuclideanLin g‖ ∂μ₀
    have h1 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖(R₁ - R₂).toEuclideanLin g‖) μ₀ :=
      by simpa [T₁, T₂, Matrix.toEuclideanCLM_apply, map_sub] using hdiff_int
    have h2 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
        ‖(R₁ - R₂).toEuclideanLin g‖ ^ 2) μ₀ := by
      have hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          ((2 : ℕ) : ℝ≥0∞) μ₀ := IsGaussian.memLp_id μ₀ _ (by simp)
      have hn2 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖ ^ 2) μ₀ := by
        simpa using hmem.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
      refine (hn2.const_mul (‖T₁ - T₂‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq]
      have hle : ‖(R₁ - R₂).toEuclideanLin g‖ ≤ ‖T₁ - T₂‖ * ‖g‖ := by
        simpa [T₁, T₂, Matrix.toEuclideanCLM_apply, map_sub] using (T₁ - T₂).le_opNorm g
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hnn : 0 ≤ ∫ g : EuclideanSpace ℝ (Fin d),
        (‖(R₁ - R₂).toEuclideanLin g‖ - m) ^ 2 ∂μ₀ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun g : EuclideanSpace ℝ (Fin d) ↦
        (‖(R₁ - R₂).toEuclideanLin g‖ - m) ^ 2) =
        fun g ↦ (‖(R₁ - R₂).toEuclideanLin g‖ ^ 2 -
          2 * m * ‖(R₁ - R₂).toEuclideanLin g‖) + m ^ 2 := by
      ext g; ring
    have hadd : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
        ‖(R₁ - R₂).toEuclideanLin g‖ ^ 2 - 2 * m * ‖(R₁ - R₂).toEuclideanLin g‖) μ₀ :=
      h2.sub (h1.const_mul (2 * m))
    rw [hexp, integral_add (f := fun g ↦ ‖(R₁ - R₂).toEuclideanLin g‖ ^ 2 -
        2 * m * ‖(R₁ - R₂).toEuclideanLin g‖) (g := fun _ ↦ m ^ 2) hadd (integrable_const (m ^ 2)),
      integral_sub h2 (h1.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hnn
    dsimp only [m] at hnn ⊢
    linarith
  have hfrob_le : ∫ g : EuclideanSpace ℝ (Fin d), ‖(R₁ - R₂).toEuclideanLin g‖ ∂μ₀ ≤
      frobNorm (R₁ - R₂) := by
    rw [integral_norm_mulVec_sq_stdGaussian (R₁ - R₂)] at hjensen
    exact (Real.le_sqrt_of_sq_le hjensen).trans_eq (Real.sqrt_sq (frobNorm_nonneg _))
  exact hw_le.trans (hfrob_le.trans (frobNorm_cfc_sqrt_sub_le hlam hS₁ hS₂ hlo₁ hlo₂))

end Papers.arxiv_2609_39144
