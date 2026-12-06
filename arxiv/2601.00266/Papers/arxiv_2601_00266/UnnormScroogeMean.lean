module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
public import Papers.arxiv_2601_00266.Defs
public import Papers.arxiv_2601_00266.UnnormScroogeOutcomes

import Papers.arxiv_2601_00266.MomentApprox
import Papers.arxiv_2601_00266.ScroogeMomentProperties
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Expected Unnormalized Projected Moment under the Unnormalized Scrooge Generator

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, App. D lines 1646–1655 and 1882–1888):
the mean unnormalized proxy projected `k`-th moment `unnormScroogeProxyMean σ k`, its Hermitian,
positive semidefinite, and symmetric-subspace invariance properties, its closed-form evaluation
`unnormScroogeProxyMean_eq`, second-moment overlap bounds `E[Re Tr(ρ̃_E^{(k)} M)] ≤ (k!)²`, and
the weighted outcome-probability second-moment bound `E[(∑_z q_z^{1-k} p_z^k)²]`.

## Main declarations
* `unnormScroogeProxyMean`, `unnormScroogeProxyMean_def`, `unnormScroogeProxyMean_apply`,
  `isHermitian_unnormScroogeProxyMean`, `posSemidef_unnormScroogeProxyMean`,
  `symSubspaceProj_mul_unnormScroogeProxyMean`: definition and structural properties.
* `integral_tensorPower_condBlockProjector_unnormScrooge`,
  `unnormScroogeProxyMean_eq_symSubspaceProj`, `unnormScroogeProxyMean_eq`: Haar average of
  conditional block projectors and closed-form proxy mean (`App. D Eq. (1650)`).
* `integral_re_trace_unnormalizedProjectedMoment_mul`,
  `integral_unnormScrooge_trace_proxy_mul_mean_le`,
  `integral_unnormScrooge_trace_proxy_mul_mean_le_factorial_sq`,
  `integral_unnormScrooge_sq_sum_weighted_prob_pow_le`: proxy-mean trace and weighted-probability
  second-moment bounds (`App. D Eqs. (1882), (1888)`).

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): App. D, lines 1646–1655 and
1882–1888 (`Eqs. (1646)–(1653), (1882)–(1888)`).

## Formalization Notes
None.
-/

public section
noncomputable section

open MeasureTheory Metric TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

namespace Papers.arxiv_2601_00266

section UnnormScroogeMean
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- Expected unnormalized proxy projected `k`-th moment under `unnormScroogeGen σ`
(`arXiv:2601.00266v3`, App. D Eq. (1646)). -/
def unnormScroogeProxyMean (σ : Matrix (dA × dB) (dA × dB) ℂ) (k : ℕ) :
    Matrix (Fin k → dA) (Fin k → dA) ℂ :=
  Matrix.of fun I J ↦
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
      unnormalizedProjectedMoment (fun z ↦ (σ.partialTraceLeft z z).re)
        (unnormScroogeGen σ φ.val.ofLp) k I J
      ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))

/-- Definitional expansion of `unnormScroogeProxyMean`. -/
theorem unnormScroogeProxyMean_def (σ : Matrix (dA × dB) (dA × dB) ℂ) (k : ℕ) :
    unnormScroogeProxyMean σ k = Matrix.of fun I J ↦
      ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        unnormalizedProjectedMoment (fun z ↦ (σ.partialTraceLeft z z).re)
          (unnormScroogeGen σ φ.val.ofLp) k I J
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) := by rfl

/-- Entrywise formula for `unnormScroogeProxyMean`. -/
@[simp, grind =] theorem unnormScroogeProxyMean_apply (σ : Matrix (dA × dB) (dA × dB) ℂ) (k : ℕ)
    (I J : Fin k → dA) :
    unnormScroogeProxyMean σ k I J =
      ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        unnormalizedProjectedMoment (fun z ↦ (σ.partialTraceLeft z z).re)
          (unnormScroogeGen σ φ.val.ofLp) k I J
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) := by rfl

/-- `unnormScroogeProxyMean σ k` is Hermitian. -/
theorem isHermitian_unnormScroogeProxyMean (σ : Matrix (dA × dB) (dA × dB) ℂ) (k : ℕ) :
    (unnormScroogeProxyMean σ k).IsHermitian := by
  ext I J; rw [Matrix.conjTranspose_apply, unnormScroogeProxyMean_apply,
    unnormScroogeProxyMean_apply, Complex.star_def, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ by
    simpa only [Complex.star_def, Matrix.conjTranspose_apply] using congrFun (congrFun
      (isHermitian_unnormalizedProjectedMoment _ (unnormScroogeGen σ φ.val.ofLp) k).eq I) J)

/-- `unnormScroogeProxyMean σ k` is positive semidefinite for `σ.PosSemidef`. -/
theorem posSemidef_unnormScroogeProxyMean {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef)
    (k : ℕ) : (unnormScroogeProxyMean σ k).PosSemidef := by
  rw [unnormScroogeProxyMean_def]
  exact posSemidef_matrix_of_integral _
    (fun φ ↦ posSemidef_unnormalizedProjectedMoment
      (fun z ↦ (partialTraceLeft_diag_nonneg hσ z).1) (unnormScroogeGen σ φ.val.ofLp) k)
    fun I J ↦ integrable_of_continuous_sphere
      (continuous_unnormalizedProjectedMoment_entry _ σ k I J)

/-- Left multiplication by `Matrix.symSubspaceProj dA k` fixes `unnormScroogeProxyMean σ k`. -/
theorem symSubspaceProj_mul_unnormScroogeProxyMean (σ : Matrix (dA × dB) (dA × dB) ℂ) (k : ℕ) :
    Matrix.symSubspaceProj dA k * unnormScroogeProxyMean σ k = unnormScroogeProxyMean σ k := by
  let q : dB → ℝ := fun z ↦ (σ.partialTraceLeft z z).re
  ext I J
  change (∑ K : Fin k → dA, Matrix.symSubspaceProj dA k I K * unnormScroogeProxyMean σ k K J) = _
  simp_rw [unnormScroogeProxyMean_apply, ← integral_const_mul]
  rw [← integral_finsetSum _ fun K _ ↦
    (integrable_of_continuous_sphere
      (continuous_unnormalizedProjectedMoment_entry q σ k K J)).const_mul _]
  exact integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ congrFun (congrFun
    (symSubspaceProj_mul_unnormalizedProjectedMoment q (unnormScroogeGen σ φ.val.ofLp) k) I) J)

/-- Expected `k`-fold tensor power of a conditional block projector under `unnormScroogeGen σ`. -/
theorem integral_tensorPower_condBlockProjector_unnormScrooge [Nonempty dA] [Nonempty dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) (z : dB) (k : ℕ) :
    (Matrix.of fun I J : Fin k → dA ↦
      ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z)) I J
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))) =
      (((Fintype.card (dA × dB) : ℂ) ^ k *
        ((Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℂ)⁻¹))) •
        (Matrix.symSubspaceProj dA k * tensorPower k (condMixedBlock σ z)) := by
  let R : Matrix dA (dA × dB) ℂ := condPullbackRaw σ z
  let Rh : Matrix (dA × dB) dA ℂ := Rᴴ
  let RK := R.kroneckerPower (Fin k)
  let RKh := Rh.kroneckerPower (Fin k)
  have hhaar (P Q : Fin k → dA × dB) :
      ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        (tensorPower k (pureStateProjector φ.val.ofLp)) P Q
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) =
        Matrix.haarStateMoment (dA × dB) k P Q := by
    simpa only [Matrix.of_apply, tensorPower_apply, pureStateProjector_apply] using congrFun
      (congrFun (Matrix.integral_uniformSphereMeasure_tensorPower_pureState (d := dA × dB) k) P) Q
  have hblk (ψ : dA × dB → ℂ) : condBlockProjector (unnormScroogeGen σ ψ) z =
      (Fintype.card (dA × dB) : ℂ) • (R * pureStateProjector ψ * Rh) := by
    ext iA jA
    have hsqrt : (Real.sqrt (Fintype.card (dA × dB)) : ℂ) *
        star (Real.sqrt (Fintype.card (dA × dB)) : ℂ) = (Fintype.card (dA × dB) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    simp only [condBlockProjector_apply, unnormScroogeGen_apply, scroogeDistortVec_def,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, pureStateProjector_apply, Rh,
      Matrix.conjTranspose_apply, R, condPullbackRaw_apply, Matrix.mulVec, dotProduct,
      star_mul', star_sum]
    rw [show ((Real.sqrt (Fintype.card (dA × dB)) : ℂ) * ∑ p, sqrtDensity σ (iA, z) p * ψ p) *
        (star (Real.sqrt (Fintype.card (dA × dB)) : ℂ) *
          ∑ q, star (sqrtDensity σ (jA, z) q) * star (ψ q)) =
        (Fintype.card (dA × dB) : ℂ) * ((∑ p, sqrtDensity σ (iA, z) p * ψ p) *
          ∑ q, star (sqrtDensity σ (jA, z) q) * star (ψ q)) by rw [← hsqrt]; ring]
    congr 1; simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have htp (ψ : dA × dB → ℂ) : tensorPower k (condBlockProjector (unnormScroogeGen σ ψ) z) =
      ((Fintype.card (dA × dB) : ℂ) ^ k) • (RK * tensorPower k (pureStateProjector ψ) * RKh) := by
    rw [hblk ψ, tensorPower_smul]; congr 1
    have hkp (M : Matrix dA dA ℂ) : tensorPower k M = M.kroneckerPower (Fin k) := by
      ext; simp [tensorPower_apply, Matrix.kroneckerPower_apply]
    have hkp' (M : Matrix (dA × dB) (dA × dB) ℂ) :
        tensorPower k M = M.kroneckerPower (Fin k) := by
      ext; simp [tensorPower_apply, Matrix.kroneckerPower_apply]
    rw [hkp, hkp', Matrix.kroneckerPower_mul, Matrix.kroneckerPower_mul]
  have hint_eq : (Matrix.of fun I J : Fin k → dA ↦
      ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z)) I J
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))) =
      ((Fintype.card (dA × dB) : ℂ) ^ k) •
        (RK * Matrix.haarStateMoment (dA × dB) k * RKh) := by
    ext I J
    have hpt (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :
        (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z)) I J =
        ((Fintype.card (dA × dB) : ℂ) ^ k) * ∑ P : Fin k → dA × dB, ∑ Q : Fin k → dA × dB,
          RK I P * ((tensorPower k (pureStateProjector φ.val.ofLp)) P Q * RKh Q J) := by
      rw [htp, Matrix.smul_apply, smul_eq_mul]; congr 1
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcont_tp (P Q : Fin k → dA × dB) : Continuous
        (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
          (tensorPower k (pureStateProjector φ.val.ofLp)) P Q) := by
      simp_rw [tensorPower_apply, pureStateProjector_apply]
      exact continuous_finsetProd _ fun r _ ↦
        ((EuclideanSpace.proj (P r)).continuous.comp continuous_subtype_val).mul
          (continuous_star.comp ((EuclideanSpace.proj (Q r)).continuous.comp
            continuous_subtype_val))
    simp_rw [Matrix.of_apply, hpt, integral_const_mul]
    rw [integral_finsetSum _ fun P _ ↦ integrable_finsetSum _ fun Q _ ↦
      ((integrable_of_continuous_sphere (hcont_tp P Q)).mul_const (RKh Q J)).const_mul (RK I P)]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [integral_finsetSum _ fun Q _ ↦
      ((integrable_of_continuous_sphere (hcont_tp P Q)).mul_const (RKh Q J)).const_mul (RK I P)]
    exact Finset.sum_congr rfl fun Q _ ↦ by
      rw [integral_const_mul, integral_mul_const, hhaar P Q]; ring
  have hRKRh : RK * RKh = tensorPower k (condMixedBlock σ z) := by
    rw [← Matrix.kroneckerPower_mul, show R * Rh = condMixedBlock σ z from
      condPullbackRaw_mul_conjTranspose hσ z]
    ext; simp [tensorPower_apply, Matrix.kroneckerPower_apply]
  rw [hint_eq, Matrix.haarStateMoment_def, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    show RK * Matrix.symSubspaceProj (dA × dB) k =
      Matrix.symSubspaceProj dA k * RK from Matrix.kroneckerPower_mul_symSubspaceProj R k,
    Matrix.mul_assoc, hRKRh]

/-- Expansion of `unnormScroogeProxyMean σ k` into symmetric projections of conditional blocks. -/
theorem unnormScroogeProxyMean_eq_symSubspaceProj [Nonempty dA] [Nonempty dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) (k : ℕ) :
    unnormScroogeProxyMean σ k =
      (((Fintype.card (dA × dB) : ℂ) ^ k *
        ((Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℂ)⁻¹))) •
        ∑ z : dB, (((σ.partialTraceLeft z z).re : ℂ) ^ (1 - (k : ℤ))) •
          (Matrix.symSubspaceProj dA k * tensorPower k (condMixedBlock σ z)) := by
  let q : dB → ℝ := fun z ↦ (σ.partialTraceLeft z z).re
  have hsum : unnormScroogeProxyMean σ k =
      ∑ z : dB, ((q z : ℂ) ^ (1 - (k : ℤ))) •
        (Matrix.of fun I J : Fin k → dA ↦
          ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
            (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z)) I J
            ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))) := by
    ext I J; rw [unnormScroogeProxyMean_apply]; simp_rw [unnormalizedProjectedMoment_apply]
    have hint_z (z : dB) : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
        ((q z : ℂ) ^ (1 - (k : ℤ))) *
          (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z)) I J)
        (uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))) := by
      refine integrable_of_continuous_sphere (continuous_const.mul ?_)
      simp_rw [tensorPower_apply, condBlockProjector_apply]
      exact continuous_finsetProd _ fun r _ ↦ (continuous_unnormScroogeGen_coord σ (I r, z)).mul
        (continuous_star.comp (continuous_unnormScroogeGen_coord σ (J r, z)))
    rw [integral_finsetSum _ fun z _ ↦ hint_z z, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, integral_const_mul]
  rw [hsum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [integral_tensorPower_condBlockProjector_unnormScrooge hσ z k, smul_comm]

/-- Closed-form evaluation of `unnormScroogeProxyMean σ k` as a mixture of conditional unnormalized
Scrooge moments (`arXiv:2601.00266v3`, App. D Eq. (1650)). -/
theorem unnormScroogeProxyMean_eq [Nonempty dA] [Nonempty dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) (k : ℕ) :
    unnormScroogeProxyMean σ k =
      (((Fintype.card dB : ℂ) ^ k * (Matrix.symSubspaceDim (Fintype.card dA) k : ℂ) /
        (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℂ))) •
        ∑ z : dB, (σ.partialTraceLeft z z) •
          unnormalizedScroogeMoment (normalizedCondMixedBlock σ z) k := by
  let q : dB → ℝ := fun z ↦ (σ.partialTraceLeft z z).re
  rw [unnormScroogeProxyMean_eq_symSubspaceProj hσ k, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hz := partialTraceLeft_diag_nonneg hσ z
  have hqz : σ.partialTraceLeft z z = (q z : ℂ) := Complex.ext rfl hz.2
  rcases hz.1.eq_or_lt with hq0 | hq_pos
  · have hq0' : q z = 0 := hq0.symm
    have hqz0 : σ.partialTraceLeft z z = 0 := by rw [hqz, hq0', Complex.ofReal_zero]
    rw [hqz0, zero_smul]
    have hcm0 : condMixedBlock σ z = 0 :=
      condMixedBlock_eq_zero_of_partialTraceLeft_re_eq_zero hσ hq0'
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [Complex.zero_re]
    · have htp0 : tensorPower k (condMixedBlock σ z) = 0 := by
        ext I J
        have hk0 : (⟨0, hk_pos⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
        rw [tensorPower_apply, Finset.prod_eq_zero hk0]
        · simp
        · rw [hcm0, Matrix.zero_apply]
      simp only [htp0, Matrix.mul_zero, smul_zero]
  · have hqne : (q z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
    have hcond_eq : condMixedBlock σ z = (q z : ℂ) • normalizedCondMixedBlock σ z := by
      rw [normalizedCondMixedBlock_def, ← hqz, smul_smul,
        mul_inv_cancel₀ (hqz ▸ hqne), one_smul]
    have hdA_pos : (Matrix.symSubspaceDim (Fintype.card dA) k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k).ne'
    rw [unnormalizedScroogeMoment_eq_mul_haarStateMoment
        (posSemidef_normalizedCondMixedBlock hσ z) k,
      hcond_eq, tensorPower_smul, Matrix.mul_smul, Matrix.haarStateMoment_def, Matrix.mul_smul,
      tensorPower_def, ← Matrix.commute_symSubspaceProj_piKronecker, ← tensorPower_def,
      hqz, Complex.ofReal_re]
    simp only [smul_smul]
    congr 1
    have hcard : (Fintype.card (dA × dB) : ℂ) ^ k =
        (Fintype.card dA : ℂ) ^ k * (Fintype.card dB : ℂ) ^ k := by
      rw [Fintype.card_prod, Nat.cast_mul, mul_pow]
    have hzpow : ((q z : ℂ) ^ (1 - (k : ℤ))) * ((q z : ℂ) ^ k) = (q z : ℂ) := by
      rw [← zpow_natCast (q z : ℂ) k, ← zpow_add₀ hqne, show (1 - (k : ℤ)) + (k : ℤ) = 1 by ring,
        zpow_one]
    rw [hcard, hzpow]; field_simp [hdA_pos]

/-- Expectation of `Re Tr(ρ̃_E^{(k)} A)` equals `Re Tr(M A)` where `M = unnormScroogeProxyMean`.
-/
theorem integral_re_trace_unnormalizedProjectedMoment_mul
    (σ : Matrix (dA × dB) (dA × dB) ℂ) (k : ℕ) (A : Matrix (Fin k → dA) (Fin k → dA) ℂ) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        (unnormalizedProjectedMoment (fun z ↦ (σ.partialTraceLeft z z).re)
          (unnormScroogeGen σ φ.val.ofLp) k * A).trace.re
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) =
      (unnormScroogeProxyMean σ k * A).trace.re := by
  let q : dB → ℝ := fun z ↦ (σ.partialTraceLeft z z).re
  have htr (B : Matrix (Fin k → dA) (Fin k → dA) ℂ) :
      (B * A).trace.re = ∑ I : Fin k → dA, ∑ J : Fin k → dA, (B I J * A J I).re := by
    change (∑ I, (B * A) I I).re = _; simp only [Matrix.mul_apply, Complex.re_sum]
  simp_rw [htr]
  have hint (I J : Fin k → dA) : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      (unnormalizedProjectedMoment q (unnormScroogeGen σ φ.val.ofLp) k I J * A J I).re)
      (uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))) :=
    integrable_of_continuous_sphere <| Complex.continuous_re.comp <|
      (continuous_unnormalizedProjectedMoment_entry q σ k I J).mul continuous_const
  rw [integral_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ hint I J]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [integral_finsetSum _ fun J _ ↦ hint I J]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hc := Complex.reCLM.integral_comp_comm
    ((integrable_of_continuous_sphere
      (continuous_unnormalizedProjectedMoment_entry q σ k I J)).mul_const (A J I))
  change _ = (unnormScroogeProxyMean σ k I J * A J I).re
  rw [unnormScroogeProxyMean_apply, ← integral_mul_const (A J I)
    (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      unnormalizedProjectedMoment q (unnormScroogeGen σ φ.val.ofLp) k I J)]
  simpa only [Complex.reCLM_apply] using hc

/-- Expectation bound `E[Re Tr(ρ̃_E^{(k)} M)] ≤ (D^k / D_k)²` under `unnormScroogeGen σ`
(`arXiv:2601.00266v3`, App. D Eq. (1882)). -/
theorem integral_unnormScrooge_trace_proxy_mul_mean_le {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.IsDensityMatrix) (k : ℕ) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        (unnormalizedProjectedMoment (fun z ↦ (σ.partialTraceLeft z z).re)
          (unnormScroogeGen σ φ.val.ofLp) k * unnormScroogeProxyMean σ k).trace.re
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) ≤
      ((Fintype.card (dA × dB) : ℝ) ^ k /
        (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ)) ^ 2 := by
  let ⟨⟨a₀, b₀⟩⟩ := hσ.nonempty; let _ : Nonempty dA := ⟨a₀⟩; let _ : Nonempty dB := ⟨b₀⟩
  rw [integral_re_trace_unnormalizedProjectedMoment_mul]
  let S : Matrix (Fin k → dA) (Fin k → dA) ℂ :=
    ∑ z : dB, (σ.partialTraceLeft z z) • tensorPower k (normalizedCondMixedBlock σ z)
  let Ps := Matrix.symSubspaceProj dA k
  have hS_psd : S.PosSemidef := Matrix.posSemidef_sum Finset.univ fun z _ ↦ by
    have hz := partialTraceLeft_diag_nonneg hσ.posSemidef z
    exact (posSemidef_tensorPower k (posSemidef_normalizedCondMixedBlock hσ.posSemidef z)).smul
      (Complex.nonneg_iff.mpr ⟨hz.1, hz.2.symm⟩)
  have hS_tr : S.trace = 1 := by
    simp only [S, Matrix.trace_sum, Matrix.trace_smul, trace_tensorPower, smul_eq_mul]
    have hterm (z : dB) :
        σ.partialTraceLeft z z * (normalizedCondMixedBlock σ z).trace ^ k =
          σ.partialTraceLeft z z := by
      have hz := partialTraceLeft_diag_nonneg hσ.posSemidef z
      rcases hz.1.eq_or_lt with hq0 | hq_pos
      · have hqz : σ.partialTraceLeft z z = 0 := Complex.ext hq0.symm hz.2
        rw [hqz, zero_mul]
      · rw [(isDensityMatrix_normalizedCondMixedBlock hσ.posSemidef hq_pos).trace, one_pow,
          mul_one]
    simp_rw [hterm]; change σ.partialTraceLeft.trace = 1
    rw [Matrix.trace_partialTraceLeft, hσ.trace]
  have hS_comm : Ps * S = S * Ps := by
    simp only [S, Ps, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [tensorPower_def, Matrix.commute_symSubspaceProj_piKronecker]
  have hM_eq : unnormScroogeProxyMean σ k =
      ((((Fintype.card (dA × dB) : ℝ) ^ k /
        (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ)) : ℝ) : ℂ) • (Ps * S) := by
    rw [unnormScroogeProxyMean_eq_symSubspaceProj hσ.posSemidef k, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_natCast, div_eq_mul_inv]
    congr 1; simp only [S, Ps, Finset.mul_sum, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hz := partialTraceLeft_diag_nonneg hσ.posSemidef z
    have hqz : σ.partialTraceLeft z z = ((σ.partialTraceLeft z z).re : ℂ) := Complex.ext rfl hz.2
    rcases hz.1.eq_or_lt with hq0 | hq_pos
    · have hq0' : (σ.partialTraceLeft z z).re = 0 := hq0.symm
      have hqz0 : σ.partialTraceLeft z z = 0 := by rw [hqz, hq0', Complex.ofReal_zero]
      rw [hqz0, zero_smul]
      have hcm0 : condMixedBlock σ z = 0 :=
        condMixedBlock_eq_zero_of_partialTraceLeft_re_eq_zero hσ.posSemidef hq0'
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp [Complex.zero_re]
      · have htp0 : tensorPower k (condMixedBlock σ z) = 0 := by
          ext I J
          have hk0 : (⟨0, hk_pos⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
          rw [tensorPower_apply, Finset.prod_eq_zero hk0]
          · simp
          · rw [hcm0, Matrix.zero_apply]
        rw [htp0, Matrix.mul_zero, smul_zero]
    · have hqne : ((σ.partialTraceLeft z z).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
      have hc : condMixedBlock σ z = ((σ.partialTraceLeft z z).re : ℂ) •
          normalizedCondMixedBlock σ z := by
        rw [normalizedCondMixedBlock_def, ← hqz, smul_smul,
          mul_inv_cancel₀ (hqz ▸ hqne), one_smul]
      rw [hc, tensorPower_smul, Matrix.mul_smul, smul_smul, ← zpow_natCast _ k, ← zpow_add₀ hqne,
        show (1 - (k : ℤ)) + (k : ℤ) = 1 by ring, zpow_one, ← hqz]
  have hMM : unnormScroogeProxyMean σ k * unnormScroogeProxyMean σ k =
      (((((Fintype.card (dA × dB) : ℝ) ^ k /
        (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ)) ^ 2 : ℝ) : ℂ)) •
        (S * S * Ps) := by
    rw [hM_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_pow, sq]; congr 1
    calc (Ps * S) * (Ps * S) = (Ps * Ps) * (S * S) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc S Ps S, ← hS_comm]; simp only [Matrix.mul_assoc]
      _ = S * S * Ps := by
          rw [Matrix.symSubspaceProj_mul_self, ← Matrix.mul_assoc, hS_comm, Matrix.mul_assoc,
            hS_comm, ← Matrix.mul_assoc]
  have hQ_psd : (S * (1 - Ps) * S).PosSemidef := by
    have hidem : (1 - Ps) * (1 - Ps) = 1 - Ps := by
      simp [Ps, sub_mul, mul_sub, Matrix.symSubspaceProj_mul_self]
    have h1h : (1 - Ps)ᴴ = 1 - Ps := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_symSubspaceProj]
    have hfac : ((1 - Ps) * S)ᴴ * ((1 - Ps) * S) = S * (1 - Ps) * S := by
      calc ((1 - Ps) * S)ᴴ * ((1 - Ps) * S)
          = (S * (1 - Ps)) * ((1 - Ps) * S) := by
            rw [Matrix.conjTranspose_mul, h1h, hS_psd.isHermitian.eq]
        _ = S * ((1 - Ps) * (1 - Ps)) * S := by simp only [Matrix.mul_assoc]
        _ = S * (1 - Ps) * S := by rw [hidem]
    rw [← hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hSSP_le : (S * S * Ps).trace.re ≤ 1 := by
    have hsub : S * (1 - Ps) * S = S * S - S * S * Ps := by
      calc S * (1 - Ps) * S = S * S - S * (Ps * S) := by
            rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.mul_assoc]
        _ = S * S - S * (S * Ps) := by rw [hS_comm]
        _ = S * S - S * S * Ps := by rw [Matrix.mul_assoc]
    have hge0 : 0 ≤ (S * S).trace.re - (S * S * Ps).trace.re := by
      have h := (Complex.nonneg_iff.mp hQ_psd.trace_nonneg).1
      rwa [hsub, Matrix.trace_sub, Complex.sub_re] at h
    have htnS : traceNorm S = 1 := by rw [traceNorm_of_posSemidef hS_psd, hS_tr, Complex.one_re]
    have hSS_le : (S * S).trace.re ≤ 1 := (Complex.re_le_norm _).trans
      ((norm_trace_le_traceNorm _).trans ((traceNorm_mul_le S S).trans_eq (by rw [htnS, mul_one])))
    linarith
  rw [hMM, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_of_le_one_right (sq_nonneg _) hSSP_le

/-- Factorial corollary `E[Re Tr(ρ̃_E^{(k)} M)] ≤ (k!)²` (`arXiv:2601.00266v3`, App. D
Eq. (1882)). -/
theorem integral_unnormScrooge_trace_proxy_mul_mean_le_factorial_sq
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.IsDensityMatrix) (k : ℕ) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        (unnormalizedProjectedMoment (fun z ↦ (σ.partialTraceLeft z z).re)
          (unnormScroogeGen σ φ.val.ofLp) k * unnormScroogeProxyMean σ k).trace.re
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) ≤
      (k.factorial : ℝ) ^ 2 := by
  have := hσ.nonempty
  refine (integral_unnormScrooge_trace_proxy_mul_mean_le hσ k).trans
    (pow_le_pow_left₀ (by positivity) ?_ 2)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k))]
  exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim (Fintype.card (dA × dB)) k

/-- Second moment bound on `∑_z q_z^{1-k} p_z^k` under `unnormScroogeGen σ`
(`arXiv:2601.00266v3`, App. D Eq. (1888)). -/
theorem integral_unnormScrooge_sq_sum_weighted_prob_pow_le
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.IsDensityMatrix) (k : ℕ)
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        (∑ z : dB, ((σ.partialTraceLeft z z).re) ^ (1 - (k : ℤ)) *
          projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ k) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) ≤
      1 + 4 * (k : ℝ) ^ 2 * ∑ z : dB,
        (σ.partialTraceLeft z z).re * hsNorm (normalizedCondMixedBlock σ z) ^ 2 := by
  let ⟨⟨a₀, b₀⟩⟩ := hσ.nonempty; let _ : Nonempty dA := ⟨a₀⟩; let _ : Nonempty dB := ⟨b₀⟩
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  let q : dB → ℝ := fun z ↦ (σ.partialTraceLeft z z).re
  let X (z : dB) (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) : ℝ :=
    scroogeWeight (condPullbackState σ z) φ.val.ofLp
  have hq_nn (z : dB) : 0 ≤ q z := (partialTraceLeft_diag_nonneg hσ.posSemidef z).1
  have hsum_q : ∑ z : dB, q z = 1 := sum_partialTraceLeft_re hσ
  have hpt (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :
      (∑ z : dB, q z ^ (1 - (k : ℤ)) *
          projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ k) ^ 2 ≤
        ∑ z : dB, q z * X z φ ^ (2 * k) := by
    have hterm (z : dB) : q z ^ (1 - (k : ℤ)) *
        projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ k =
        Real.sqrt (q z) * (Real.sqrt (q z) * X z φ ^ k) := by
      rcases (hq_nn z).eq_or_lt with hq0 | hq_pos
      · have hq0' : q z = 0 := hq0.symm
        have hp0 : projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z = 0 :=
          projOutcomeProb_unnormScroogeGen_eq_zero hσ.posSemidef hq0' _
        rw [hq0', hp0, Real.sqrt_zero, zero_mul]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · norm_num
        · rw [zero_pow hk_pos.ne', mul_zero]
      · rw [projOutcomeProb_eq_mul_scroogeWeight_condPullbackState hσ.posSemidef hq_pos, mul_pow,
          ← mul_assoc, ← zpow_natCast (q z) k, ← zpow_add₀ hq_pos.ne',
          show (1 - (k : ℤ)) + (k : ℤ) = 1 by ring, zpow_one, ← mul_assoc,
          Real.mul_self_sqrt hq_pos.le]
    simp_rw [hterm]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_
    have h1 : ∑ z : dB, Real.sqrt (q z) ^ 2 = 1 := by
      rw [← hsum_q]; exact Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt (hq_nn z)
    rw [h1, one_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hq_nn z), ← pow_mul, mul_comm k 2]
  have hint_lhs : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      (∑ z : dB, q z ^ (1 - (k : ℤ)) *
        projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ k) ^ 2) μS := by
    refine integrable_of_continuous_sphere ?_
    simp_rw [projOutcomeProb_def]
    exact (continuous_finsetSum _ fun z _ ↦ continuous_const.mul <|
      (continuous_finsetSum _ fun iA _ ↦
        ((continuous_unnormScroogeGen_coord σ (iA, z)).norm).pow 2).pow k).pow 2
  have hint_rhs (z : dB) : Integrable (fun φ ↦ q z * X z φ ^ (2 * k)) μS :=
    (integrable_of_continuous_sphere ((continuous_scroogeWeight _).pow (2 * k))).const_mul (q z)
  refine (integral_mono hint_lhs (integrable_finsetSum _ fun z _ ↦ hint_rhs z) hpt).trans ?_
  rw [integral_finsetSum _ fun z _ ↦ hint_rhs z]
  have hz_bound (z : dB) (hq_pos : 0 < q z) : ∫ φ, X z φ ^ (2 * k) ∂μS ≤
      1 + 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2 := by
    have hd := isDensityMatrix_condPullbackState hσ.posSemidef hq_pos
    have hhs := hsNorm_condPullbackState hσ.posSemidef hq_pos
    have hch : (2 * Nat.choose (2 * k) 2 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
      exact_mod_cast (two_mul_choose_two_le_sq_nat (2 * k)).trans_eq (by ring)
    have h2le : 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm (condPullbackState σ z) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hch (hsNorm_nonneg (condPullbackState σ z))
      have hsm := hsmall z; rw [← hhs] at hsm; linarith
    have hlt : (Nat.choose (2 * k) 2 : ℝ) * hsNorm (condPullbackState σ z) < 1 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose (2 * k) 2))
        (hsNorm_nonneg (condPullbackState σ z))]
    have hmom := integral_scroogeWeight_pow_le hd (2 * k) hlt
    have hden_pos : 0 < 1 - (Nat.choose (2 * k) 2 : ℝ) * hsNorm (condPullbackState σ z) := by
      linarith
    have h2sub : 1 ≤ 2 * (1 - (Nat.choose (2 * k) 2 : ℝ) * hsNorm (condPullbackState σ z)) := by
      linarith
    have hdiv : (Nat.choose (2 * k) 2 : ℝ) * hsNorm (condPullbackState σ z) ^ 2 /
        (1 - (Nat.choose (2 * k) 2 : ℝ) * hsNorm (condPullbackState σ z)) ≤
        4 * (k : ℝ) ^ 2 * hsNorm (condPullbackState σ z) ^ 2 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : (Nat.choose (2 * k) 2 : ℝ) * hsNorm (condPullbackState σ z) ^ 2 ≤
          (2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm (condPullbackState σ z) ^ 2) *
            (1 - (Nat.choose (2 * k) 2 : ℝ) * hsNorm (condPullbackState σ z)) := by
        calc _ ≤ ((Nat.choose (2 * k) 2 : ℝ) * hsNorm (condPullbackState σ z) ^ 2) *
              (2 * (1 - (Nat.choose (2 * k) 2 : ℝ) * hsNorm (condPullbackState σ z))) :=
            le_mul_of_one_le_right (by positivity) h2sub
          _ = _ := by ring
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hch (sq_nonneg (hsNorm (condPullbackState σ z)))) hden_pos.le
      exact h1.trans h2
    rw [← hhs]; linarith
  calc ∑ z : dB, ∫ φ, q z * X z φ ^ (2 * k) ∂μS
      = ∑ z : dB, q z * ∫ φ, X z φ ^ (2 * k) ∂μS :=
        Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    _ ≤ ∑ z : dB, q z * (1 + 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        rcases (hq_nn z).eq_or_lt with hq0 | hq_pos
        · simp [← hq0]
        · exact mul_le_mul_of_nonneg_left (hz_bound z hq_pos) hq_pos.le
    _ = 1 + 4 * (k : ℝ) ^ 2 * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) ^ 2 := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, hsum_q]
        rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun z _ ↦ by ring

end UnnormScroogeMean

end Papers.arxiv_2601_00266
