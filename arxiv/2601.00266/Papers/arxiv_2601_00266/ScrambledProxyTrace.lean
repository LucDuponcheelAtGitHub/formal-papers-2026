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
public import Papers.arxiv_2601_00266.ScrambledUnitaryDesign

import Papers.arxiv_2601_00266.MomentApprox
import Papers.arxiv_2601_00266.ScrambledOverlap
import Papers.arxiv_2601_00266.ScrambledProxyBounds
import Papers.arxiv_2601_00266.ScroogeApprox
import Papers.arxiv_2601_00266.ScroogeMomentProperties
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Proxy Trace-Norm and Normalization Error Bounds under `2k`-Design Scrambling

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, App. E l.2288–2317): symmetric-subspace
conversion of the proxy Hilbert–Schmidt variance bound to trace norm, integrability and unit trace
norm of scrambled `projectedMoment`, and the relative-error `2k`-design normalization error bound
comparing `projectedMoment` against the uniform-weight `unnormalizedProjectedMoment`.

## Main declarations
* `scrambled_2kdesign_proxy_traceNorm_le`: proxy trace-norm bound (`App. E l.2288–2293`).
* `traceNorm_projectedMoment_eq_one`, `integrable_projectedMoment_entry`,
  `aestronglyMeasurable_traceNorm_projected_sub_unnormalized`: normalization and measurability
  infrastructure for scrambled projected moments.
* `scrambled_2kdesign_norm_sub_proxy_le`: relative-error `2k`-design normalization error bound
  (`App. E l.2294–2317`).

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): App. E l.2288–2317.

## Formalization Notes
None.
-/

public section
noncomputable section

open MeasureTheory Metric ProbabilityTheory TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace Papers.arxiv_2601_00266

/-! ### 1. Proxy trace-norm bound -/

/-- **Relative `2k`-design proxy trace-norm bound (`arXiv:2601.00266v3`, App. E
l.2288–2293).** Converts `scrambled_2kdesign_proxy_hsNorm_sq_le` to trace norm on the
symmetric subspace via `traceNorm_le_sqrt_symSubspaceDim_mul_hsNorm` and Cauchy–Schwarz. -/
theorem scrambled_2kdesign_proxy_traceNorm_le {Ω dA dB : Type*}
    [MeasurableSpace Ω] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Matrix.unitaryGroup dB ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hdes : IsRelativeUnitaryDesign μ U (2 * k) ε)
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1)
    (hAB : Fintype.card dA ≤ Fintype.card dB)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) *
      hsNorm ((pureStateProjector ψ).partialTraceRight) ≤ 1)
    (hlow : 2 * (Nat.choose k 2 : ℝ) *
      (Matrix.schattenNorm 4 ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ≤ 1) :
    ∫ ω : Ω,
        traceNorm (unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹)
          (scrambledBipartiteState (U ω).1 ψ) k -
          unnormalizedScroogeMoment ((pureStateProjector ψ).partialTraceRight) k) ∂μ ≤
      Real.sqrt
        (((Fintype.card dA : ℝ) *
            hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ^ k *
          (8 * ε + 4 * (k : ℝ) ^ 2 *
            (effDim4 ((pureStateProjector ψ).partialTraceRight))⁻¹) +
        2 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ε +
        18 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
          (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / (Fintype.card dB : ℝ)) := by
  obtain ⟨_, _⟩ := nonempty_of_unit_bipartite hψ
  let σA := (pureStateProjector ψ).partialTraceRight
  let q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  let M := unnormalizedScroogeMoment σA k
  let D (ω : Ω) :=
    unnormalizedProjectedMoment q (scrambledBipartiteState (U ω).1 ψ) k - M
  have hσA_dm : σA.IsDensityMatrix := isDensityMatrix_partialTraceRight_pureStateProjector hψ
  have hnormU (ω : Ω) :
      ∑ p : dA × dB, ‖scrambledBipartiteState (U ω).1 ψ p‖ ^ 2 = 1 := by
    rw [norm_sq_scrambledBipartiteState, hψ]
  have hpt (ω : Ω) :
      traceNorm (D ω) ≤ Real.sqrt (Matrix.symSubspaceDim (Fintype.card dA) k) * hsNorm (D ω) :=
    traceNorm_le_sqrt_symSubspaceDim_mul_hsNorm (by
      rw [Matrix.mul_sub, symSubspaceProj_mul_unnormalizedProjectedMoment,
        symSubspaceProj_mul_unnormalizedScroogeMoment])
  have htn_m : AEStronglyMeasurable (fun ω ↦ traceNorm (D ω)) μ :=
    continuous_traceNorm.comp_aestronglyMeasurable
      ((aestronglyMeasurable_matrix_of_entries fun I J ↦
        aestronglyMeasurable_unnormalizedProjectedMoment_entry hU q ψ k I J).sub
        aestronglyMeasurable_const)
  have hhs_sq_m : AEStronglyMeasurable (fun ω ↦ hsNorm (D ω) ^ 2) μ := by
    have hsq_eq (ω : Ω) : hsNorm (D ω) ^ 2 = (D ω * D ω).trace.re :=
      hsNorm_sq_of_isHermitian
        ((isHermitian_unnormalizedProjectedMoment q _ k).sub
          (isHermitian_unnormalizedScroogeMoment σA k))
    simp_rw [hsq_eq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, D, Matrix.sub_apply]
    exact Complex.continuous_re.comp_aestronglyMeasurable <|
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun I _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun J _ ↦
          (((aestronglyMeasurable_unnormalizedProjectedMoment_entry hU q ψ k I J).sub
            aestronglyMeasurable_const).mul
          ((aestronglyMeasurable_unnormalizedProjectedMoment_entry hU q ψ k J I).sub
            aestronglyMeasurable_const))
  have hhs_m : AEStronglyMeasurable (fun ω ↦ hsNorm (D ω)) μ := by
    rw [show (fun ω ↦ hsNorm (D ω)) = fun ω ↦ Real.sqrt (hsNorm (D ω) ^ 2) from
      funext fun ω ↦ (Real.sqrt_sq (hsNorm_nonneg _)).symm]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hhs_sq_m
  have hhs_sq_int : Integrable (fun ω ↦ hsNorm (D ω) ^ 2) μ := by
    refine (integrable_const (((Fintype.card dB : ℝ) ^ k + traceNorm M) ^ 2)).mono' hhs_sq_m
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (hsNorm_nonneg _) ?_ 2
    refine (hsNorm_le_traceNorm _).trans ((traceNorm_sub_le _ 0 _).trans ?_)
    simp only [sub_zero, zero_sub, traceNorm_neg]
    refine add_le_add ?_ le_rfl
    rw [traceNorm_of_posSemidef
      (posSemidef_unnormalizedProjectedMoment (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) _ k)]
    simp only [unnormalizedProjectedMoment_def, Matrix.trace_sum, Matrix.trace_smul,
      trace_tensorPower, trace_condBlockProjector, smul_eq_mul, Complex.re_sum]
    calc ∑ z : dB, (((q z : ℂ) ^ (1 - (k : ℤ))) *
          ((projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z : ℂ) ^ k)).re
        ≤ ∑ _z : dB, (Fintype.card dB : ℝ) ^ (k - 1) := Finset.sum_le_sum fun z _ ↦ by
          have hp_le1 : projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ≤ 1 := by
            have hsum := sum_projOutcomeProb (scrambledBipartiteState (U ω).1 ψ)
            rw [hnormU ω] at hsum
            exact (Finset.single_le_sum (fun x _ ↦ projOutcomeProb_nonneg _ x)
              (Finset.mem_univ z)).trans_eq hsum
          have hqz : ((q z : ℂ) ^ (1 - (k : ℤ)) *
              (projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z : ℂ) ^ k).re =
              (Fintype.card dB : ℝ) ^ (k - 1) *
                projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ k := by
            rw [← Complex.ofReal_zpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
              Complex.ofReal_re]
            congr 1; simp only [q, inv_zpow', neg_sub]
            rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
          rw [hqz]
          exact mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _)
            (pow_le_one₀ (projOutcomeProb_nonneg _ _) hp_le1)
      _ = (Fintype.card dB : ℝ) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← pow_succ',
            Nat.sub_add_cancel hk]
  have hhs_int : Integrable (fun ω ↦ hsNorm (D ω)) μ :=
    Integrable.mono' ((integrable_const (1 : ℝ)).add hhs_sq_int) hhs_m
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hsNorm_nonneg _)]
        simp only [Pi.add_apply]
        have := hsNorm_nonneg (D ω)
        nlinarith only [this, sq_nonneg (hsNorm (D ω) - 1)])
  have htn_int : Integrable (fun ω ↦ traceNorm (D ω)) μ :=
    (hhs_int.const_mul (Real.sqrt (Matrix.symSubspaceDim (Fintype.card dA) k))).mono' htn_m
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (traceNorm_nonneg _)]; exact hpt ω)
  have hcs := integral_le_sqrt_integral_sq hhs_m hhs_sq_int
  have h2k_hs := scrambled_2kdesign_proxy_hsNorm_sq_le hU hk hdes hψ hAB hDB hsmall2k hlow
  have hfac_dim := factorial_mul_symSubspaceDim_le_two_mul_pow_of_low hσA_dm k hlow
  calc ∫ ω, traceNorm (D ω) ∂μ
      ≤ ∫ ω, Real.sqrt (Matrix.symSubspaceDim (Fintype.card dA) k) * hsNorm (D ω) ∂μ :=
        integral_mono htn_int (hhs_int.const_mul _) hpt
    _ = Real.sqrt (Matrix.symSubspaceDim (Fintype.card dA) k) * ∫ ω, hsNorm (D ω) ∂μ :=
        integral_const_mul _ _
    _ ≤ Real.sqrt (Matrix.symSubspaceDim (Fintype.card dA) k) *
          Real.sqrt (∫ ω, hsNorm (D ω) ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
    _ = Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
          ∫ ω, hsNorm (D ω) ^ 2 ∂μ) := (Real.sqrt_mul (Nat.cast_nonneg _) _).symm
    _ ≤ Real.sqrt _ := by
        refine Real.sqrt_le_sqrt ?_
        have h1 := mul_le_mul_of_nonneg_left h2k_hs
          (Nat.cast_nonneg (Matrix.symSubspaceDim (Fintype.card dA) k))
        have hnormH (V : Matrix.unitaryGroup dB ℂ) :
            ∑ p : dA × dB, ‖scrambledBipartiteState V.1 ψ p‖ ^ 2 = 1 := by
          rw [norm_sq_scrambledBipartiteState, hψ]
        have hε_nn : 0 ≤ ε := nonneg_of_isRelativeOperatorApprox_unit hnormH hnormU
          (isRelativeOperatorApprox_scrambledBipartiteState hU hdes ψ)
          (fun I ↦ integrable_tensorPower_scrambledBipartiteState
            aestronglyMeasurable_haar_id ψ (2 * k) I I)
          (fun I ↦ integrable_tensorPower_scrambledBipartiteState hU ψ (2 * k) I I)
        have hcoef_nn : 0 ≤ 4 * ε + 2 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹ :=
          add_nonneg (mul_nonneg (by norm_num) hε_nn)
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
              (inv_nonneg.mpr (effDim4_nonneg σA)))
        have h2 : (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
            ((k.factorial : ℝ) * hsNorm σA ^ (2 * k) *
              (4 * ε + 2 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹)) ≤
            ((Fintype.card dA : ℝ) * hsNorm σA ^ 2) ^ k *
              (8 * ε + 4 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹) := by
          calc (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
                ((k.factorial : ℝ) * hsNorm σA ^ (2 * k) *
                  (4 * ε + 2 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹))
              = ((k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)) *
                  (hsNorm σA ^ (2 * k) * (4 * ε + 2 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹)) := by ring
            _ ≤ (2 * (Fintype.card dA : ℝ) ^ k) *
                  (hsNorm σA ^ (2 * k) * (4 * ε + 2 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹)) :=
                mul_le_mul_of_nonneg_right hfac_dim
                  (mul_nonneg (pow_nonneg (hsNorm_nonneg σA) _) hcoef_nn)
            _ = ((Fintype.card dA : ℝ) * hsNorm σA ^ 2) ^ k *
                  (8 * ε + 4 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹) := by
                rw [mul_pow, ← pow_mul]; ring
        linarith [show (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
            (18 * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / (Fintype.card dB : ℝ)) =
          18 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
            (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / (Fintype.card dB : ℝ) by ring]

/-! ### 2. Normalization, measurability, and normalization-error bound -/

private lemma inv_factorial_mul_symSubspaceDim_bound {D k : ℕ} (hD : 0 < D) :
    (D : ℝ) ^ k / (k.factorial * Matrix.symSubspaceDim D k : ℝ) ≤ 1 ∧
      1 - (Nat.choose k 2 : ℝ) / (D : ℝ) ≤
        (D : ℝ) ^ k / (k.factorial * Matrix.symSubspaceDim D k : ℝ) := by
  have hfk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hDk_pos : (0 : ℝ) < (Matrix.symSubspaceDim D k : ℝ) :=
    Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos hD k)
  refine ⟨?_, pow_div_factorial_mul_symSubspaceDim_ge hD k⟩
  rw [div_le_one (mul_pos hfk_pos hDk_pos)]
  exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim D k

private lemma aestronglyMeasurable_projOutcomeProb {Ω dA dB : Type*} [MeasurableSpace Ω]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] {μ : Measure Ω}
    {U : Ω → Matrix.unitaryGroup dB ℂ} (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ)
    (ψ : dA × dB → ℂ) (z : dB) :
    AEStronglyMeasurable (fun ω ↦ projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z) μ := by
  simp_rw [projOutcomeProb_def, scrambledBipartiteState_apply]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun _ _ ↦
    ((continuous_norm.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
        (((continuous_apply_apply z b).comp_aestronglyMeasurable hU).mul
          aestronglyMeasurable_const))).pow 2)

private lemma integrable_projOutcomeProb_pow {Ω dA dB : Type*} [MeasurableSpace Ω] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Matrix.unitaryGroup dB ℂ} (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ)
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) (z : dB) (m : ℕ) :
    Integrable (fun ω ↦ projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ m) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    ((aestronglyMeasurable_projOutcomeProb hU ψ z).pow m)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hp_le1 : projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ≤ 1 := by
    have hsum := sum_projOutcomeProb (scrambledBipartiteState (U ω).1 ψ)
    rw [norm_sq_scrambledBipartiteState, hψ] at hsum
    exact (Finset.single_le_sum (fun x _ ↦ projOutcomeProb_nonneg _ x)
      (Finset.mem_univ z)).trans_eq hsum
  rw [Real.norm_of_nonneg (pow_nonneg (projOutcomeProb_nonneg _ z) m)]
  exact pow_le_one₀ (projOutcomeProb_nonneg _ z) hp_le1

/-- Every normalized bipartite pure state `Φ` yields `traceNorm (projectedMoment Φ k) = 1`. -/
theorem traceNorm_projectedMoment_eq_one {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    {Φ : dA × dB → ℂ} (hΦ : ∑ p : dA × dB, ‖Φ p‖ ^ 2 = 1) (k : ℕ) :
    traceNorm (projectedMoment Φ k) = 1 := by
  rw [traceNorm_of_posSemidef (posSemidef_projectedMoment Φ k), projectedMoment_def,
    Matrix.trace_sum]
  have htr_z (z : dB) : (((projOutcomeProb Φ z : ℂ) ^ (1 - (k : ℤ))) •
      tensorPower k (condBlockProjector Φ z)).trace = (projOutcomeProb Φ z : ℂ) := by
    rw [Matrix.trace_smul, trace_tensorPower, trace_condBlockProjector, smul_eq_mul]
    by_cases hp0 : projOutcomeProb Φ z = 0
    · rw [hp0]; cases k <;> simp
    · have hc : (projOutcomeProb Φ z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0
      rw [← zpow_natCast, ← zpow_add₀ hc, show (1 - (k : ℤ)) + (k : ℤ) = 1 by omega, zpow_one]
  simp_rw [htr_z, ← Complex.ofReal_sum, sum_projOutcomeProb, hΦ, Complex.ofReal_one, Complex.one_re]

/-- Entrywise integrability of `projectedMoment (scrambledBipartiteState (U ω).1 ψ) k`. -/
theorem integrable_projectedMoment_entry {Ω dA dB : Type*} [MeasurableSpace Ω]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → Matrix.unitaryGroup dB ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {ψ : dA × dB → ℂ}
    (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) (k : ℕ) (I J : Fin k → dA) :
    Integrable (fun ω ↦ projectedMoment (scrambledBipartiteState (U ω).1 ψ) k I J) μ := by
  have hp_m (z : dB) := aestronglyMeasurable_projOutcomeProb hU ψ z
  have hzpow_m (z : dB) : AEStronglyMeasurable (fun ω ↦
      ((projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z : ℂ) ^ (1 - (k : ℤ)))) μ := by
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.cast_zero, sub_zero, zpow_one]
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hp_m z)
    · have h1k : 1 - (k : ℤ) = -((k - 1 : ℕ) : ℤ) := by omega
      have hfn : (fun ω ↦
          ((projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z : ℂ) ^ (1 - (k : ℤ)))) =
          fun ω ↦ (((projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1))⁻¹ : ℝ) :
            ℂ) :=
        funext fun ω ↦ by
          rw [h1k, zpow_neg, zpow_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
      rw [hfn]
      exact Complex.continuous_ofReal.aestronglyMeasurable.comp_measurable
        ((hp_m z).measurable_mk.pow_const (k - 1)).inv |>.congr (by
          filter_upwards [(hp_m z).ae_eq_mk] with ω hω; simp [hω])
  have hblk_m (z : dB) : AEStronglyMeasurable (fun ω ↦
      (tensorPower k (condBlockProjector (scrambledBipartiteState (U ω).1 ψ) z)) I J) μ := by
    simp_rw [tensorPower_apply, condBlockProjector_apply, scrambledBipartiteState_apply]
    exact Finset.aestronglyMeasurable_fun_prod Finset.univ fun _ _ ↦
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
        (((continuous_apply_apply z b).comp_aestronglyMeasurable hU).mul
          aestronglyMeasurable_const)).mul
        (continuous_star.comp_aestronglyMeasurable
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
            (((continuous_apply_apply z b).comp_aestronglyMeasurable hU).mul
              aestronglyMeasurable_const)))
  have hmeas : AEStronglyMeasurable (fun ω ↦
      projectedMoment (scrambledBipartiteState (U ω).1 ψ) k I J) μ := by
    simp_rw [projectedMoment_apply]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun z _ ↦ (hzpow_m z).mul (hblk_m z)
  refine (integrable_const (1 : ℝ)).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have htn := traceNorm_projectedMoment_eq_one
    (by rw [norm_sq_scrambledBipartiteState, hψ] :
      ∑ p : dA × dB, ‖scrambledBipartiteState (U ω).1 ψ p‖ ^ 2 = 1) k
  calc ‖projectedMoment (scrambledBipartiteState (U ω).1 ψ) k I J‖
      ≤ ‖projectedMoment (scrambledBipartiteState (U ω).1 ψ) k‖ :=
        Matrix.norm_apply_le_l2_opNorm _ I J
    _ ≤ traceNorm (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k) := by
        rw [← opNorm_def]; exact opNorm_le_traceNorm _
    _ = 1 := htn

/-- `AEStronglyMeasurable` of the trace norm between scrambled `projectedMoment` and
`unnormalizedProjectedMoment`. -/
theorem aestronglyMeasurable_traceNorm_projected_sub_unnormalized {Ω dA dB : Type*}
    [MeasurableSpace Ω] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Matrix.unitaryGroup dB ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {ψ : dA × dB → ℂ}
    (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) (q : dB → ℝ) (k : ℕ) :
    AEStronglyMeasurable (fun ω ↦ traceNorm (projectedMoment (scrambledBipartiteState (U ω).1 ψ)
      k - unnormalizedProjectedMoment q (scrambledBipartiteState (U ω).1 ψ) k)) μ :=
  continuous_traceNorm.comp_aestronglyMeasurable
    ((aestronglyMeasurable_matrix_of_entries fun I J ↦
      (integrable_projectedMoment_entry hU hψ k I J).aestronglyMeasurable).sub
      (aestronglyMeasurable_matrix_of_entries fun I J ↦
        aestronglyMeasurable_unnormalizedProjectedMoment_entry hU q ψ k I J))

private lemma two_mul_choose_k_sub_one_le {k : ℕ} :
    (Nat.choose (k - 1) 2 : ℝ) ≤ (Nat.choose (2 * k) 2 : ℝ) :=
  Nat.cast_le.mpr (Nat.choose_le_choose 2 (by omega))

private lemma two_mul_choose_2k_sub_2_le {k : ℕ} :
    (Nat.choose (2 * k - 2) 2 : ℝ) ≤ (Nat.choose (2 * k) 2 : ℝ) :=
  Nat.cast_le.mpr (Nat.choose_le_choose 2 (by omega))

private lemma scrambled_2kdesign_norm_sub_proxy_term {Ω dA dB : Type*}
    [MeasurableSpace Ω] [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [Nonempty dB]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Matrix.unitaryGroup dB ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε_nn : 0 ≤ ε) (hdes : IsRelativeUnitaryDesign μ U (2 * k) ε)
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) *
      hsNorm ((pureStateProjector ψ).partialTraceRight) ≤ 1)
    (z : dB) :
    Real.sqrt (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ 2 ∂μ) *
      Real.sqrt (1 - 2 / ((Fintype.card dB : ℝ)⁻¹ ^ (k - 1)) *
          (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ) +
        1 / ((Fintype.card dB : ℝ)⁻¹ ^ (2 * k - 2)) *
          (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (2 * k - 2) ∂μ)) ≤
      (1 / (Fintype.card dB : ℝ)) * Real.sqrt
        (16 * ε * (1 + ε) + 16 * (Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dB : ℝ) +
          32 * (Nat.choose (2 * k) 2 : ℝ) *
            hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) := by
  let σA := (pureStateProjector ψ).partialTraceRight
  let q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  let DB : ℝ := (Fintype.card dB : ℝ)
  let μH := TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)
  let Rbnd : ℝ := 16 * ε * (1 + ε) + 16 * (Nat.choose (2 * k) 2 : ℝ) / DB +
    32 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2
  have hDB_pos : 0 < DB := Nat.cast_pos.mpr Fintype.card_pos
  have hσA_dm : σA.IsDensityMatrix := isDensityMatrix_partialTraceRight_pureStateProjector hψ
  have hnormH (V : Matrix.unitaryGroup dB ℂ) :
      ∑ p : dA × dB, ‖scrambledBipartiteState V.1 ψ p‖ ^ 2 = 1 :=
    (norm_sq_scrambledBipartiteState V ψ).trans hψ
  have hnormU (ω : Ω) : ∑ p : dA × dB, ‖scrambledBipartiteState (U ω).1 ψ p‖ ^ 2 = 1 :=
    (norm_sq_scrambledBipartiteState (U ω) ψ).trans hψ
  have hintH_2k :=
    integrable_tensorPower_scrambledBipartiteState aestronglyMeasurable_haar_id ψ (2 * k)
  have hintU_2k := integrable_tensorPower_scrambledBipartiteState hU ψ (2 * k)
  have h2k_rel := isRelativeOperatorApprox_scrambledBipartiteState hU hdes ψ
  have hk1_rel := isRelativeOperatorApprox_ensembleMoment_of_le (l := k - 1) (by omega)
    hnormH hnormU h2k_rel hintH_2k hintU_2k
  have h2_rel := isRelativeOperatorApprox_ensembleMoment_of_le (l := 2) (by omega)
    hnormH hnormU h2k_rel hintH_2k hintU_2k
  have h2k2_rel := isRelativeOperatorApprox_ensembleMoment_of_le (l := 2 * k - 2) (by omega)
    hnormH hnormU h2k_rel hintH_2k hintU_2k
  have hsm_2_lt : (Nat.choose 2 2 : ℝ) * hsNorm σA < 1 := by
    have hch : (Nat.choose 2 2 : ℝ) ≤ (Nat.choose (2 * k) 2 : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose 2 (by omega))
    have := mul_le_mul_of_nonneg_right hch (hsNorm_nonneg σA); linarith
  have hsm_2k2_lt : (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm σA < 1 := by
    have := mul_le_mul_of_nonneg_right (two_mul_choose_2k_sub_2_le (k := k)) (hsNorm_nonneg σA)
    linarith
  have h2 := (isRelativeOperatorApprox_projOutcomeProb_pow h2_rel
    (fun I ↦ integrable_tensorPower_scrambledBipartiteState aestronglyMeasurable_haar_id ψ 2 I I)
    (fun I ↦ integrable_tensorPower_scrambledBipartiteState hU ψ 2 I I) z).2
  have hk1 := (isRelativeOperatorApprox_projOutcomeProb_pow hk1_rel
    (fun I ↦
      integrable_tensorPower_scrambledBipartiteState aestronglyMeasurable_haar_id ψ (k - 1) I I)
    (fun I ↦ integrable_tensorPower_scrambledBipartiteState hU ψ (k - 1) I I) z).1
  have h2k2 := (isRelativeOperatorApprox_projOutcomeProb_pow h2k2_rel
    (fun I ↦ integrable_tensorPower_scrambledBipartiteState
      aestronglyMeasurable_haar_id ψ (2 * k - 2) I I)
    (fun I ↦ integrable_tensorPower_scrambledBipartiteState hU ψ (2 * k - 2) I I) z).2
  have hH2 : ∫ V, projOutcomeProb (scrambledBipartiteState V.1 ψ) z ^ 2 ∂μH ≤ 2 / DB ^ 2 := by
    have hfac : DB ^ 2 ≤ ((2 : ℕ).factorial * Matrix.symSubspaceDim (Fintype.card dB) 2 : ℝ) := by
      dsimp only [DB]; exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim _ 2
    have hmom := (mul_le_mul_of_nonneg_right hfac
      (integral_nonneg fun V ↦ pow_nonneg (projOutcomeProb_nonneg _ z) 2)).trans
      (integral_haar_scrambled_projOutcomeProb_pow_le hψ z 2 hsm_2_lt)
    have hch2 : 2 * (Nat.choose 2 2 : ℝ) * hsNorm σA ≤ 1 := by
      have hch : (Nat.choose 2 2 : ℝ) ≤ (Nat.choose (2 * k) 2 : ℝ) :=
        Nat.cast_le.mpr (Nat.choose_le_choose 2 (by omega))
      nlinarith [hsNorm_nonneg σA]
    have hle2 := hmom.trans (one_add_choose_ratio_le_two hσA_dm hch2)
    rwa [le_div_iff₀ (pow_pos hDB_pos 2), mul_comm]
  have hU2 : ∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ 2 ∂μ ≤
      (1 + ε) * (2 / DB ^ 2) := h2.trans (mul_le_mul_of_nonneg_left hH2 (by linarith))
  have hHk1_lb : (1 - (Nat.choose (k - 1) 2 : ℝ) / DB) / DB ^ (k - 1) ≤
      ∫ V, projOutcomeProb (scrambledBipartiteState V.1 ψ) z ^ (k - 1) ∂μH := by
    have hge := integral_haar_scrambled_projOutcomeProb_pow_ge hψ z (k - 1)
    have h1_le : 1 ≤ 1 + (Nat.choose (k - 1) 2 : ℝ) * hsNorm σA ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    have hpos_m : (0 : ℝ) <
        ((k - 1).factorial * Matrix.symSubspaceDim (Fintype.card dB) (k - 1) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos _))
    have hE_ge : ((k - 1).factorial *
        Matrix.symSubspaceDim (Fintype.card dB) (k - 1) : ℝ)⁻¹ ≤
        ∫ V, projOutcomeProb (scrambledBipartiteState V.1 ψ) z ^ (k - 1) ∂μH := by
      rw [inv_le_iff_one_le_mul₀ hpos_m, mul_comm]; exact h1_le.trans hge
    have hDB_ge :=
      (inv_factorial_mul_symSubspaceDim_bound (k := k - 1) (Fintype.card_pos (α := dB))).2
    have hdiv_ge : (1 - (Nat.choose (k - 1) 2 : ℝ) / DB) / DB ^ (k - 1) ≤
        ((k - 1).factorial * Matrix.symSubspaceDim (Fintype.card dB) (k - 1) : ℝ)⁻¹ := by
      rw [div_le_iff₀ (pow_pos hDB_pos _)]
      calc 1 - (Nat.choose (k - 1) 2 : ℝ) / DB
          ≤ DB ^ (k - 1) / ((k - 1).factorial *
              Matrix.symSubspaceDim (Fintype.card dB) (k - 1) : ℝ) := hDB_ge
        _ = ((k - 1).factorial *
              Matrix.symSubspaceDim (Fintype.card dB) (k - 1) : ℝ)⁻¹ * DB ^ (k - 1) := by ring
    exact hdiv_ge.trans hE_ge
  have hH2k2_ub : ∫ V, projOutcomeProb (scrambledBipartiteState V.1 ψ) z ^ (2 * k - 2) ∂μH ≤
      (1 + 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2) / DB ^ (2 * k - 2) := by
    have hfac : DB ^ (2 * k - 2) ≤ ((2 * k - 2).factorial *
        Matrix.symSubspaceDim (Fintype.card dB) (2 * k - 2) : ℝ) := by
      dsimp only [DB]; exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim _ _
    have hmom := (mul_le_mul_of_nonneg_right hfac
      (integral_nonneg fun V ↦ pow_nonneg (projOutcomeProb_nonneg _ z) _)).trans
      (integral_haar_scrambled_projOutcomeProb_pow_le hψ z (2 * k - 2) hsm_2k2_lt)
    have hratio : (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm σA ^ 2 /
        (1 - (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm σA) ≤
        2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 := by
      have hch := two_mul_choose_2k_sub_2_le (k := k)
      have hden : (1 : ℝ) / 2 ≤ 1 - (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm σA := by
        have := mul_le_mul_of_nonneg_right hch (hsNorm_nonneg σA); linarith
      rw [div_le_iff₀ (by linarith)]
      have h1 : (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm σA ^ 2 ≤
          (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 :=
        mul_le_mul_of_nonneg_right hch (sq_nonneg _)
      have hnn : 0 ≤ (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 := by positivity
      nlinarith
    have hle : DB ^ (2 * k - 2) *
        ∫ V, projOutcomeProb (scrambledBipartiteState V.1 ψ) z ^ (2 * k - 2) ∂μH ≤
        1 + 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 := by
      have hm' : DB ^ (2 * k - 2) *
          ∫ V, projOutcomeProb (scrambledBipartiteState V.1 ψ) z ^ (2 * k - 2) ∂μH ≤
          1 + (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm σA ^ 2 /
            (1 - (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm σA) := hmom
      linarith
    rwa [le_div_iff₀ (pow_pos hDB_pos _), mul_comm]
  have hq1 : 1 / q z ^ (k - 1) = DB ^ (k - 1) := by simp [q, DB]
  have hq2 : 1 / q z ^ (2 * k - 2) = DB ^ (2 * k - 2) := by simp [q, DB]
  have hk1_prod : (1 - ε) * (1 - (Nat.choose (k - 1) 2 : ℝ) / DB) ≤
      (1 / q z ^ (k - 1)) *
        (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ) := by
    have hpow_ne : DB ^ (k - 1) ≠ 0 := (pow_pos hDB_pos _).ne'
    have hE_ge_prod : (1 - ε) * ((1 - (Nat.choose (k - 1) 2 : ℝ) / DB) / DB ^ (k - 1)) ≤
        ∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ := by
      rcases le_or_gt 0 (1 - ε) with h1e | h1e
      · exact (mul_le_mul_of_nonneg_left hHk1_lb h1e).trans hk1
      · have hprob_nn : 0 ≤
            ∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ :=
          integral_nonneg fun _ ↦ pow_nonneg (projOutcomeProb_nonneg _ _) _
        have hc : 0 ≤ 1 - (Nat.choose (k - 1) 2 : ℝ) / DB := by
          have hch := two_mul_choose_k_sub_one_le (k := k)
          rw [sub_nonneg, div_le_iff₀ hDB_pos]; linarith
        exact (mul_nonpos_of_nonpos_of_nonneg h1e.le
          (div_nonneg hc (pow_nonneg hDB_pos.le _))).trans hprob_nn
    have h1 := mul_le_mul_of_nonneg_left hE_ge_prod (pow_nonneg hDB_pos.le (k - 1))
    rw [hq1]; exact h1.trans_eq' (by field_simp [hpow_ne])
  have h2k2_prod : 1 / q z ^ (2 * k - 2) *
      (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (2 * k - 2) ∂μ) ≤
      (1 + ε) * (1 + 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2) := by
    rw [hq2]
    have h1 := h2k2.trans (mul_le_mul_of_nonneg_left hH2k2_ub (by linarith))
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hDB_pos.le (2 * k - 2))
    rwa [show DB ^ (2 * k - 2) * ((1 + ε) *
        ((1 + 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2) / DB ^ (2 * k - 2))) =
      (1 + ε) * (1 + 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2) by
      field_simp [(pow_pos hDB_pos _).ne']] at h2
  have hrad_nn : 0 ≤ 1 - 2 / q z ^ (k - 1) *
        (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ) +
      1 / q z ^ (2 * k - 2) *
        (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (2 * k - 2) ∂μ) := by
    have := integral_nonneg (μ := μ) fun ω ↦
      sq_nonneg (1 - projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) /
        q z ^ (k - 1))
    have hexp : (fun ω ↦ (1 - projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) /
          q z ^ (k - 1)) ^ 2) = fun ω ↦
        1 - (2 / q z ^ (k - 1)) *
          projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) +
        (1 / q z ^ (2 * k - 2)) *
          projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (2 * k - 2) := by
      funext ω; rw [show 2 * k - 2 = (k - 1) * 2 by omega, pow_mul, pow_mul]
      field_simp [(pow_pos (inv_pos.mpr hDB_pos) (k - 1)).ne']; ring
    have hint_k1 := integrable_projOutcomeProb_pow hU hψ z (k - 1)
    have hint_2k2 := integrable_projOutcomeProb_pow hU hψ z (2 * k - 2)
    rw [hexp, integral_sub_add_real (integrable_const 1) (hint_k1.const_mul _)
      (hint_2k2.const_mul _), integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul] at this
    exact this
  have h_nn1 : 0 ≤ ∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hprod_le :
      (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ 2 ∂μ) *
        (1 - 2 / q z ^ (k - 1) *
            (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ) +
          1 / q z ^ (2 * k - 2) *
            (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (2 * k - 2) ∂μ)) ≤
      (1 / DB) ^ 2 * Rbnd := by
    have hrad_bnd :
        1 - 2 / q z ^ (k - 1) *
            (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ) +
          1 / q z ^ (2 * k - 2) *
            (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (2 * k - 2) ∂μ) ≤
        3 * ε + 2 * (Nat.choose (2 * k) 2 : ℝ) / DB +
          2 * (1 + ε) * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 := by
      have h1 : 2 * ((Nat.choose (k - 1) 2 : ℝ) / DB) ≤ 2 * (Nat.choose (2 * k) 2 : ℝ) / DB :=
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (two_mul_choose_k_sub_one_le (k := k)) hDB_pos.le)
          zero_le_two).trans_eq (mul_div_assoc _ _ _).symm
      have h2 : 0 ≤ 2 * ε * ((Nat.choose (k - 1) 2 : ℝ) / DB) :=
        mul_nonneg (mul_nonneg zero_le_two hε_nn) (div_nonneg (Nat.cast_nonneg _) hDB_pos.le)
      have hk1_2 : 2 * ((1 - ε) * (1 - (Nat.choose (k - 1) 2 : ℝ) / DB)) ≤
          2 / q z ^ (k - 1) *
            (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ) := by
        rw [show (2 / q z ^ (k - 1)) *
            (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ) =
          2 * ((1 / q z ^ (k - 1)) *
            (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ)) by ring]
        linarith only [hk1_prod]
      linarith only [hk1_2, h2k2_prod, h1, h2]
    rcases le_or_gt ε 1 with hε1 | hε1
    · have h8_le : 2 * (1 + ε) * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 ≤
          4 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 := by
        have hnn : 0 ≤ (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        nlinarith only [hε1, hnn]
      have hrad_4 :
          1 - 2 / q z ^ (k - 1) *
              (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ) +
            1 / q z ^ (2 * k - 2) *
              (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (2 * k - 2) ∂μ) ≤
          3 * ε + 2 * (Nat.choose (2 * k) 2 : ℝ) / DB +
            4 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 := by linarith only [hrad_bnd, h8_le]
      have hU2_4 : ∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ 2 ∂μ ≤
          4 * (1 / DB) ^ 2 := by
        have h4 : (1 + ε) * (2 / DB ^ 2) ≤ 2 * (2 / DB ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [hε1])
            (div_nonneg (by norm_num) (sq_nonneg DB))
        exact (hU2.trans h4).trans_eq (by ring)
      calc _ ≤ (4 * (1 / DB) ^ 2) * (3 * ε + 2 * (Nat.choose (2 * k) 2 : ℝ) / DB +
              4 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2) :=
            mul_le_mul hU2_4 hrad_4 hrad_nn (by positivity)
        _ = (1 / DB) ^ 2 * (12 * ε + 8 * (Nat.choose (2 * k) 2 : ℝ) / DB +
              16 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2) := by ring
        _ ≤ (1 / DB) ^ 2 * Rbnd := mul_le_mul_of_nonneg_left (by
            have h1 : 12 * ε ≤ 16 * ε * (1 + ε) := by nlinarith only [hε_nn]
            have h2 : 8 * (Nat.choose (2 * k) 2 : ℝ) / DB ≤
                16 * (Nat.choose (2 * k) 2 : ℝ) / DB :=
              div_le_div_of_nonneg_right
                (by linarith only [Nat.cast_nonneg (α := ℝ) (Nat.choose (2 * k) 2)]) hDB_pos.le
            have h3 : 16 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 ≤
                32 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 := by
              have hnn : 0 ≤ (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 :=
                mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
              linarith only [hnn]
            dsimp only [Rbnd]; linarith only [h1, h2, h3]) (sq_nonneg _)
    · have h2k_hs2 : (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 ≤ 1 / 2 := by
        have h1 := hsNorm_le_one_of_isDensityMatrix hσA_dm
        have hnn : 0 ≤ (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA :=
          mul_nonneg (Nat.cast_nonneg _) (hsNorm_nonneg σA)
        rw [sq, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left h1 hnn).trans (by rw [mul_one]; linarith only [hsmall2k])
      have hrad_gt1 :
          1 - 2 / q z ^ (k - 1) *
              (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ) +
            1 / q z ^ (2 * k - 2) *
              (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (2 * k - 2) ∂μ) ≤
          2 * (1 + ε) + 1 := by
        have hprob_nn : 0 ≤ 2 / q z ^ (k - 1) *
            ∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ :=
          mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr hDB_pos.le) _))
            (integral_nonneg fun _ ↦ pow_nonneg (projOutcomeProb_nonneg _ _) _)
        have h12 : 1 + 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 ≤ 2 := by
          linarith only [h2k_hs2]
        have hmul := mul_le_mul_of_nonneg_left h12 (by linarith only [hε_nn] : 0 ≤ 1 + ε)
        linarith only [h2k2_prod, hmul, hprob_nn]
      calc _ ≤ ((1 + ε) * (2 / DB ^ 2)) * (2 * (1 + ε) + 1) :=
            mul_le_mul hU2 hrad_gt1 hrad_nn (by positivity)
        _ = (1 / DB) ^ 2 * (4 * ε ^ 2 + 10 * ε + 6) := by ring
        _ ≤ (1 / DB) ^ 2 * Rbnd := mul_le_mul_of_nonneg_left (by
            have h1 : 4 * ε ^ 2 + 10 * ε + 6 ≤ 16 * ε * (1 + ε) := by nlinarith only [hε1]
            have h2 : 0 ≤ 16 * (Nat.choose (2 * k) 2 : ℝ) / DB :=
              div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hDB_pos.le
            have h3 : 0 ≤ 32 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 :=
              mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)
            dsimp only [Rbnd]; linarith only [h1, h2, h3]) (sq_nonneg _)
  change Real.sqrt (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ 2 ∂μ) *
      Real.sqrt (1 - 2 / q z ^ (k - 1) *
          (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (k - 1) ∂μ) +
        1 / q z ^ (2 * k - 2) *
          (∫ ω, projOutcomeProb (scrambledBipartiteState (U ω).1 ψ) z ^ (2 * k - 2) ∂μ)) ≤
    (1 / DB) * Real.sqrt Rbnd
  rw [← Real.sqrt_mul h_nn1]
  calc Real.sqrt _ ≤ Real.sqrt ((1 / DB) ^ 2 * Rbnd) := Real.sqrt_le_sqrt hprod_le
    _ = (1 / DB) * Real.sqrt Rbnd := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (one_div_nonneg.mpr hDB_pos.le)]

/-- **Normalization error bound (`arXiv:2601.00266v3`, App. E l.2294–2317).** For any
relative-error unitary `2k`-design `(μ, U)` on `dB`, bounds the expected trace distance between the
normalized projected `k`-th moment and the uniform-weight proxy moment. -/
theorem scrambled_2kdesign_norm_sub_proxy_le {Ω dA dB : Type*}
    [MeasurableSpace Ω] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Matrix.unitaryGroup dB ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hdes : IsRelativeUnitaryDesign μ U (2 * k) ε)
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) *
      hsNorm ((pureStateProjector ψ).partialTraceRight) ≤ 1) :
    ∫ ω : Ω, traceNorm
        (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k -
          unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹)
            (scrambledBipartiteState (U ω).1 ψ) k) ∂μ ≤
      Real.sqrt
        (16 * ε * (1 + ε) + 16 * (Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dB : ℝ) +
          32 * (Nat.choose (2 * k) 2 : ℝ) *
            hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) := by
  obtain ⟨_, _⟩ := nonempty_of_unit_bipartite hψ
  let q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  let DB : ℝ := (Fintype.card dB : ℝ)
  have hDB_pos : 0 < DB := Nat.cast_pos.mpr Fintype.card_pos
  have hnormH (V : Matrix.unitaryGroup dB ℂ) :
      ∑ p : dA × dB, ‖scrambledBipartiteState V.1 ψ p‖ ^ 2 = 1 :=
    (norm_sq_scrambledBipartiteState V ψ).trans hψ
  have hnormU (ω : Ω) : ∑ p : dA × dB, ‖scrambledBipartiteState (U ω).1 ψ p‖ ^ 2 = 1 :=
    (norm_sq_scrambledBipartiteState (U ω) ψ).trans hψ
  have hε_nn : 0 ≤ ε := nonneg_of_isRelativeOperatorApprox_unit hnormH hnormU
    (isRelativeOperatorApprox_scrambledBipartiteState hU hdes ψ)
    (fun I ↦ integrable_tensorPower_scrambledBipartiteState
      aestronglyMeasurable_haar_id ψ (2 * k) I I)
    (fun I ↦ integrable_tensorPower_scrambledBipartiteState hU ψ (2 * k) I I)
  refine (integral_traceNorm_projectedMoment_sub_unnormalized_le
    (μ := μ) (Ψ := fun ω ↦ scrambledBipartiteState (U ω).1 ψ)
    (q := q) (fun _ ↦ inv_pos.mpr hDB_pos) hk
    (aestronglyMeasurable_traceNorm_projected_sub_unnormalized hU hψ q k)
    (fun z ↦ integrable_projOutcomeProb_pow hU hψ z 2)
    (fun z ↦ integrable_projOutcomeProb_pow hU hψ z (2 * k - 2))).trans ?_
  calc _ ≤ ∑ _z : dB, (1 / DB) * Real.sqrt
          (16 * ε * (1 + ε) + 16 * (Nat.choose (2 * k) 2 : ℝ) / DB +
            32 * (Nat.choose (2 * k) 2 : ℝ) *
              hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) :=
        Finset.sum_le_sum fun z _ ↦
          scrambled_2kdesign_norm_sub_proxy_term hU hk hε_nn hdes hψ hDB hsmall2k z
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        simp [DB, hDB_pos.ne']

end Papers.arxiv_2601_00266
