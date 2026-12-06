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

public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import Papers.arxiv_2601_00266.Defs
public import Papers.arxiv_2601_00266.ScrambledOverlap
public import Papers.arxiv_2601_00266.ScrambledUnitaryDesign
public import Papers.arxiv_2601_00266.ThermalHamiltonian

import Mathlib.Probability.Distributions.Uniform
import Papers.arxiv_2601_00266.MomentApprox
import Papers.arxiv_2601_00266.ScrambledProxyBounds
import Papers.arxiv_2601_00266.ScrambledProxyTrace
import Papers.arxiv_2601_00266.ScroogeApprox
import Papers.arxiv_2601_00266.ScroogeMomentProperties
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Emergent Scrooge `k`-Designs from Scrambled Measurement Bases

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, Sec. III.C `thm:ScroogeByMeasBasis`,
Sec. III.C.1, App. E `thm:2kdesign_meas`, App. E.1): integrability, relative `2k`-design trace
bounds, Haar/exact-design/Markov corollaries, thermal Gibbs purifications on `dA × (dA × dB')`,
Gaussian spectral-bulk bounds, and a concrete non-maximally-mixed witness.

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): Sec. III.C (l. 551–580),
App. E (l. 2201–2403), matching the `O(D_{A,k} ε)` variance transfer term in `main_v8.tex:2204`.
-/

public section
noncomputable section

open MeasureTheory Metric ProbabilityTheory TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace Papers.arxiv_2601_00266

/-! ### 1. Main scrambled measurement-basis Scrooge `k`-design bounds -/
section MainScrambledBasisBounds

/-- Integrability of `traceNorm (projectedMoment ((I_A ⊗ U_B) ψ) k - scroogeMoment σA k)`. -/
theorem integrable_traceNorm_scrambledProjected_sub_scrooge {Ω dA dB : Type*}
    [MeasurableSpace Ω] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Matrix.unitaryGroup dB ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {ψ : dA × dB → ℂ}
    (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) (k : ℕ) :
    Integrable (fun ω ↦ traceNorm (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k -
      scroogeMoment ((pureStateProjector ψ).partialTraceRight) k)) μ := by
  let σA := (pureStateProjector ψ).partialTraceRight
  have hm : AEStronglyMeasurable (fun ω ↦ traceNorm
      (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k - scroogeMoment σA k)) μ :=
    continuous_traceNorm.comp_aestronglyMeasurable
      ((aestronglyMeasurable_matrix_of_entries fun I J ↦
        (integrable_projectedMoment_entry hU hψ k I J).aestronglyMeasurable).sub
        aestronglyMeasurable_const)
  refine (integrable_const (2 : ℝ)).mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 : traceNorm (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k) = 1 :=
    traceNorm_projectedMoment_eq_one (by rw [norm_sq_scrambledBipartiteState, hψ]) k
  have h2 := traceNorm_scroogeMoment (isDensityMatrix_partialTraceRight_pureStateProjector hψ) k
  have htri := traceNorm_sub_le (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k) 0
    (scroogeMoment σA k)
  rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
  simp only [sub_zero, zero_sub, traceNorm_neg] at htri; linarith

/-- Integrability of `traceDist (projectedMoment ((I_A ⊗ U_B) ψ) k) (scroogeMoment σA k)`. -/
theorem integrable_traceDist_scrambledProjected_sub_scrooge {Ω dA dB : Type*}
    [MeasurableSpace Ω] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Matrix.unitaryGroup dB ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {ψ : dA × dB → ℂ}
    (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) (k : ℕ) :
    Integrable (fun ω ↦ traceDist (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k)
      (scroogeMoment ((pureStateProjector ψ).partialTraceRight) k)) μ := by
  simp_rw [traceDist_def]
  exact (integrable_traceNorm_scrambledProjected_sub_scrooge hU hψ k).const_mul _

private lemma traceNorm_scroogeMoment_sub_unnormalized_of_choose2k {dA : Type*}
    [Fintype dA] [DecidableEq dA] {σA : Matrix dA dA ℂ} (hσA : σA.IsDensityMatrix)
    {k : ℕ} (hk : 1 ≤ k) (h2k : 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ≤ 1) :
    traceNorm (scroogeMoment σA k - unnormalizedScroogeMoment σA k) ≤ 2 * (k : ℝ) * hsNorm σA := by
  have hch : (Nat.choose (2 * (k - 1)) 2 : ℝ) ≤ (Nat.choose (2 * k) 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 (by omega)
  have hsm := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch zero_le_two)
    (hsNorm_nonneg σA)).trans h2k
  have hvar : Real.sqrt (((Fintype.card dA : ℝ) * hsNorm σA ^ 2 - 1) /
      ((Fintype.card dA : ℝ) + 1)) ≤ hsNorm σA :=
    (Real.sqrt_le_sqrt ((div_le_iff₀ (Nat.cast_add_one_pos (Fintype.card dA))).mpr <| by
      nlinarith [sq_nonneg (hsNorm σA)])).trans_eq (Real.sqrt_sq (hsNorm_nonneg σA))
  have hle := mul_le_mul_of_nonneg_left (hsNorm_le_one_of_isDensityMatrix hσA) (mul_nonneg
    (mul_nonneg zero_le_two (Nat.cast_nonneg (Nat.choose (2 * (k - 1)) 2))) (hsNorm_nonneg σA))
  have hsec : Real.sqrt (1 + 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σA ^ 2) ≤ 2 :=
    (Real.sqrt_le_sqrt (by linarith : _ ≤ (2 : ℝ) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  exact (traceNorm_scroogeMoment_sub_unnormalized_sharp hσA hk hsm).trans <| (mul_le_mul
    (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le k 1)) hvar (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    hsec (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hsNorm_nonneg σA))).trans_eq
    (by ring)

private lemma integrable_traceNorm_proxy_sub_unnormalizedScrooge {Ω dA dB : Type*}
    [MeasurableSpace Ω] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Matrix.unitaryGroup dB ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {ψ : dA × dB → ℂ}
    (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ traceNorm (unnormalizedProjectedMoment
      (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹) (scrambledBipartiteState (U ω).1 ψ) k -
        unnormalizedScroogeMoment ((pureStateProjector ψ).partialTraceRight) k)) μ := by
  let q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  let M := unnormalizedScroogeMoment ((pureStateProjector ψ).partialTraceRight) k
  have hm : AEStronglyMeasurable (fun ω ↦ traceNorm
      (unnormalizedProjectedMoment q (scrambledBipartiteState (U ω).1 ψ) k - M)) μ :=
    continuous_traceNorm.comp_aestronglyMeasurable
      ((aestronglyMeasurable_matrix_of_entries fun I J ↦
        aestronglyMeasurable_unnormalizedProjectedMoment_entry hU q ψ k I J).sub
        aestronglyMeasurable_const)
  refine (integrable_const ((Fintype.card dB : ℝ) ^ k + traceNorm M)).mono' hm
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have htri := traceNorm_sub_le
    (unnormalizedProjectedMoment q (scrambledBipartiteState (U ω).1 ψ) k) 0 M
  rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
  simp only [sub_zero, zero_sub, traceNorm_neg] at htri
  refine htri.trans (add_le_add ?_ le_rfl)
  rw [traceNorm_of_posSemidef (posSemidef_unnormalizedProjectedMoment
    (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) _ k)]
  simp only [unnormalizedProjectedMoment_def, Matrix.trace_sum, Matrix.trace_smul,
    trace_tensorPower, trace_condBlockProjector, smul_eq_mul, Complex.re_sum]
  refine (Finset.sum_le_sum fun z _ ↦ ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← pow_succ', Nat.sub_add_cancel hk])
  have hs := sum_projOutcomeProb (scrambledBipartiteState (U ω).1 ψ)
  rw [norm_sq_scrambledBipartiteState, hψ] at hs
  have hp1 := (Finset.single_le_sum (fun x _ ↦ projOutcomeProb_nonneg _ x)
    (Finset.mem_univ z)).trans_eq hs
  have hqz : q z ^ (1 - (k : ℤ)) = (Fintype.card dB : ℝ) ^ (k - 1) := by
    simp only [q, inv_zpow', neg_sub]
    rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [← Complex.ofReal_zpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, hqz]
  exact mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _)
    (pow_le_one₀ (projOutcomeProb_nonneg _ _) hp1)

/-- **Emergent Scrooge `k`-design from a `2k`-design measurement basis (`arXiv:2601.00266v3`,
Sec. III.C `thm:ScroogeByMeasBasis` and App. E `thm:2kdesign_meas`).** -/
theorem scrambledBasis_2kdesign_bound {Ω dA dB : Type*} [MeasurableSpace Ω] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Matrix.unitaryGroup dB ℂ} (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {k : ℕ}
    (hk : 1 ≤ k) {ε : ℝ} (hdes : IsRelativeUnitaryDesign μ U (2 * k) ε) {ψ : dA × dB → ℂ}
    (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) (hAB : Fintype.card dA ≤ Fintype.card dB)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ≤
      1) (hlow : 2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4
      ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ≤ 1) :
    ∫ ω : Ω, traceNorm (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k -
      scroogeMoment ((pureStateProjector ψ).partialTraceRight) k) ∂μ ≤
      Real.sqrt (((Fintype.card dA : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ^ k
        * (8 * ε + 4 * (k : ℝ) ^ 2 * (effDim4 ((pureStateProjector ψ).partialTraceRight))⁻¹) +
        2 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ε +
        18 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * (k.factorial : ℝ) ^ 2 *
          (k : ℝ) ^ 2 / (Fintype.card dB : ℝ)) +
      Real.sqrt (16 * ε * (1 + ε) + 16 * (Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dB : ℝ) +
        32 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) +
      2 * (k : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) := by
  let σA := (pureStateProjector ψ).partialTraceRight
  let q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  let M := unnormalizedScroogeMoment σA k; let S := scroogeMoment σA k
  let P (ω : Ω) := projectedMoment (scrambledBipartiteState (U ω).1 ψ) k
  let Q (ω : Ω) := unnormalizedProjectedMoment q (scrambledBipartiteState (U ω).1 ψ) k
  have h1 := integrable_traceNorm_scrambledProjected_sub_scrooge hU hψ k
  have h2 := integrable_traceNorm_proxy_sub_unnormalizedScrooge hU hψ hk
  have h3 : Integrable (fun ω ↦ traceNorm (P ω - Q ω)) μ :=
    ((h1.add h2).add (integrable_const (traceNorm (S - M)))).mono'
      (aestronglyMeasurable_traceNorm_projected_sub_unnormalized hU hψ q k)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
        have ha := traceNorm_sub_le (P ω) S (Q ω); have hb := traceNorm_sub_le S M (Q ω)
        rw [traceNorm_sub_comm S (Q ω)] at ha
        rw [traceNorm_sub_comm S (Q ω), traceNorm_sub_comm M (Q ω)] at hb
        simp only [Pi.add_apply]; linarith)
  have h23 : Integrable (fun ω ↦ traceNorm (Q ω - M) + traceNorm (P ω - Q ω)) μ := h2.add h3
  have hRHS : Integrable (fun ω ↦
      traceNorm (Q ω - M) + traceNorm (P ω - Q ω) + traceNorm (S - M)) μ :=
    h23.add (integrable_const (traceNorm (S - M)))
  have hint_tri : ∫ ω, traceNorm (P ω - S) ∂μ ≤
      (∫ ω, traceNorm (Q ω - M) ∂μ) + (∫ ω, traceNorm (P ω - Q ω) ∂μ) + traceNorm (S - M) := by
    refine (integral_mono h1 hRHS fun ω ↦ ?_).trans_eq ?_
    · have ha := traceNorm_sub_le (P ω) (Q ω) S; have hb := traceNorm_sub_le (Q ω) M S
      rw [traceNorm_sub_comm M S] at hb; linarith
    · rw [integral_add h23 (integrable_const (traceNorm (S - M))), integral_add h2 h3,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hA := scrambled_2kdesign_proxy_traceNorm_le hU hk hdes hψ hAB hDB hsmall2k hlow
  have hB := scrambled_2kdesign_norm_sub_proxy_le hU hk hdes hψ hDB hsmall2k
  have hC := traceNorm_scroogeMoment_sub_unnormalized_of_choose2k
    (isDensityMatrix_partialTraceRight_pureStateProjector hψ) hk hsmall2k
  change ∫ ω, traceNorm (P ω - S) ∂μ ≤ _; linarith

/-- **Unified effective-dimension bound (`arXiv:2601.00266v3`, Sec. III.C Eq. (562) and App. E
Eq. (2162)).** -/
theorem scrambledBasis_effectiveDim_bound {Ω dA dB : Type*} [MeasurableSpace Ω] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Matrix.unitaryGroup dB ℂ} (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {k : ℕ}
    (hk : 1 ≤ k) {ε : ℝ} (hdes : IsRelativeUnitaryDesign μ U (2 * k) ε) {ψ : dA × dB → ℂ}
    (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) (hAB : Fintype.card dA ≤ Fintype.card dB)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ≤
      1) (hlow : 2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4
      ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ≤ 1) :
    ∫ ω : Ω, traceNorm (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k -
      scroogeMoment ((pureStateProjector ψ).partialTraceRight) k) ∂μ ≤
      Real.sqrt (((Fintype.card dA : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ^ k
        * (72 * ε * (1 + ε) + 216 * (k : ℝ) ^ 2 *
          (effDim4 ((pureStateProjector ψ).partialTraceRight))⁻¹) +
        6 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ε +
        150 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * (k.factorial : ℝ) ^ 2 *
          (k : ℝ) ^ 2 / (Fintype.card dB : ℝ)) := by
  obtain ⟨_, _⟩ := nonempty_of_unit_bipartite hψ
  let σA := (pureStateProjector ψ).partialTraceRight
  have hσA_dm := isDensityMatrix_partialTraceRight_pureStateProjector hψ
  have hε_nn : 0 ≤ ε := nonneg_of_isRelativeOperatorApprox_unit
    (fun V ↦ (norm_sq_scrambledBipartiteState V ψ).trans hψ)
    (fun ω ↦ (norm_sq_scrambledBipartiteState (U ω) ψ).trans hψ)
    (isRelativeOperatorApprox_scrambledBipartiteState hU hdes ψ)
    (fun I ↦ integrable_tensorPower_scrambledBipartiteState aestronglyMeasurable_haar_id ψ _ I I)
    (fun I ↦ integrable_tensorPower_scrambledBipartiteState hU ψ (2 * k) I I)
  let DA : ℝ := (Fintype.card dA : ℝ); let DB : ℝ := (Fintype.card dB : ℝ)
  let DAk : ℝ := (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)
  let P := (DA * hsNorm σA ^ 2) ^ k; let Z := DAk * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / DB
  let T₁ := P * (8 * ε + 4 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹) + 2 * DAk * ε + 18 * Z
  let T₂ := 16 * ε * (1 + ε) + 16 * (Nat.choose (2 * k) 2 : ℝ) / DB +
    32 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2
  let T₃ := 4 * (k : ℝ) ^ 2 * hsNorm σA ^ 2
  have hP1 : 1 ≤ P := one_le_pow₀ (one_le_card_mul_hsNorm_sq hσA_dm)
  have hDAk1 : 1 ≤ DAk := Nat.one_le_cast.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k)
  have hfk1 : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
  have hDB_pos : 0 < DB := Nat.cast_pos.mpr Fintype.card_pos
  have hch2k : (Nat.choose (2 * k) 2 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
    have h : 2 * (Nat.choose (2 * k) 2 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
      exact_mod_cast (two_mul_choose_two_le_sq (2 * k)).trans_eq (by ring : (2 * k) ^ 2 = 4 * k ^ 2)
    linarith
  have hhs_eff : hsNorm σA ^ 2 ≤ (effDim4 σA)⁻¹ := by
    rw [inv_effDim4_eq]; exact hsNorm_sq_le_schattenNorm_four_pow_four_div_hsNorm_pow_four hσA_dm
  have hεP : 3 * (P * (8 * ε) + 16 * ε * (1 + ε)) ≤ 72 * (P * (ε * (1 + ε))) := by
    have h8 : 8 * ε ≤ 8 * ε * (1 + ε) := le_mul_of_one_le_right (by positivity) (by linarith)
    have h16 := le_mul_of_one_le_left (by positivity : 0 ≤ 16 * ε * (1 + ε)) hP1
    nlinarith [mul_le_mul_of_nonneg_left h8 (by linarith : 0 ≤ P)]
  have h16ch : 16 * (Nat.choose (2 * k) 2 : ℝ) / DB ≤ 32 * Z := by
    have h1 := one_le_mul_of_one_le_of_one_le hDAk1 (by nlinarith : (1 : ℝ) ≤ (k.factorial : ℝ) ^ 2)
    have hnum : 16 * (Nat.choose (2 * k) 2 : ℝ) ≤ 32 * DAk * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 :=
      by nlinarith [hch2k, h1, sq_nonneg (k : ℝ)]
    exact (div_le_div_of_nonneg_right hnum hDB_pos.le).trans_eq (by dsimp only [Z]; ring)
  have hP_eff : (k : ℝ) ^ 2 * hsNorm σA ^ 2 ≤ P * ((k : ℝ) ^ 2 * (effDim4 σA)⁻¹) :=
    (mul_le_mul_of_nonneg_left hhs_eff (sq_nonneg _)).trans
      (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (effDim4_nonneg σA))) hP1)
  have h32a : 32 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2 ≤
      64 * ((k : ℝ) ^ 2 * hsNorm σA ^ 2) := by nlinarith [sq_nonneg (hsNorm σA), hch2k]
  have hsum : 3 * (T₁ + T₂ + T₃) ≤ P * (72 * ε * (1 + ε) + 216 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹) +
      6 * DAk * ε + 150 * DAk * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / DB := by
    dsimp only [T₁, T₂, T₃]
    rw [show P * (8 * ε + 4 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹) =
        P * (8 * ε) + 4 * (P * ((k : ℝ) ^ 2 * (effDim4 σA)⁻¹)) by ring,
      show P * (72 * ε * (1 + ε) + 216 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹) =
        72 * (P * (ε * (1 + ε))) + 216 * (P * ((k : ℝ) ^ 2 * (effDim4 σA)⁻¹)) by ring,
      show 150 * DAk * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / DB = 150 * Z by dsimp only [Z]; ring,
      show 4 * (k : ℝ) ^ 2 * hsNorm σA ^ 2 = 4 * ((k : ℝ) ^ 2 * hsNorm σA ^ 2) by ring]; linarith
  have hT1_nn : 0 ≤ T₁ := by dsimp only [T₁, P, DA, DAk, Z]; have := effDim4_nonneg σA; positivity
  have hT2_nn : 0 ≤ T₂ := by dsimp only [T₂]; positivity
  have hT3_nn : 0 ≤ T₃ := by dsimp only [T₃]; positivity
  have h3sq : Real.sqrt T₁ + Real.sqrt T₂ + Real.sqrt T₃ ≤ Real.sqrt (3 * (T₁ + T₂ + T₃)) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le <| Real.sqrt_le_sqrt <| by
      nlinarith [sq_nonneg (Real.sqrt T₁ - Real.sqrt T₂), sq_nonneg (Real.sqrt T₂ - Real.sqrt T₃),
        sq_nonneg (Real.sqrt T₃ - Real.sqrt T₁), Real.mul_self_sqrt hT1_nn,
        Real.mul_self_sqrt hT2_nn, Real.mul_self_sqrt hT3_nn]
  have h2k : ∫ ω, traceNorm (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k -
      scroogeMoment σA k) ∂μ ≤ Real.sqrt T₁ + Real.sqrt T₂ + Real.sqrt T₃ := by
    have hbd : ∫ ω, traceNorm (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k -
        scroogeMoment σA k) ∂μ ≤ Real.sqrt T₁ + Real.sqrt T₂ + 2 * (k : ℝ) * hsNorm σA := by
      have h := scrambledBasis_2kdesign_bound hU hk hdes hψ hAB hDB hsmall2k hlow
      rwa [show 18 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * (k.factorial : ℝ) ^ 2 *
          (k : ℝ) ^ 2 / (Fintype.card dB : ℝ) = 18 * Z by dsimp only [DAk, DB, Z]; ring] at h
    rwa [show 2 * (k : ℝ) * hsNorm σA = Real.sqrt T₃ by
      rw [show T₃ = (2 * (k : ℝ) * hsNorm σA) ^ 2 by dsimp only [T₃]; ring,
        Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k)) (hsNorm_nonneg σA))]
      ] at hbd
  exact h2k.trans (h3sq.trans (Real.sqrt_le_sqrt hsum))

/-- Trace-distance corollary of `scrambledBasis_2kdesign_bound`. -/
theorem scrambledBasis_2kdesign_traceDist_bound {Ω dA dB : Type*} [MeasurableSpace Ω] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Matrix.unitaryGroup dB ℂ} (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {k : ℕ}
    (hk : 1 ≤ k) {ε : ℝ} (hdes : IsRelativeUnitaryDesign μ U (2 * k) ε) {ψ : dA × dB → ℂ}
    (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) (hAB : Fintype.card dA ≤ Fintype.card dB)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ≤
      1) (hlow : 2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4
      ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ≤ 1) :
    ∫ ω : Ω, traceDist (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k)
      (scroogeMoment ((pureStateProjector ψ).partialTraceRight) k) ∂μ ≤
      (1 / 2 : ℝ) * (Real.sqrt (((Fintype.card dA : ℝ) *
          hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ^ k *
        (8 * ε + 4 * (k : ℝ) ^ 2 * (effDim4 ((pureStateProjector ψ).partialTraceRight))⁻¹) +
        2 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ε +
        18 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * (k.factorial : ℝ) ^ 2 *
          (k : ℝ) ^ 2 / (Fintype.card dB : ℝ)) +
      Real.sqrt (16 * ε * (1 + ε) + 16 * (Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dB : ℝ) +
        32 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) +
      2 * (k : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight)) := by
  simp_rw [traceDist_def, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (scrambledBasis_2kdesign_bound hU hk hdes hψ hAB hDB hsmall2k hlow) (by positivity)

end MainScrambledBasisBounds

/-! ### 2. Exact Haar, finite `2k`-design, and Markov concentration corollaries -/
section SpecializationsAndMarkov

/-- Exact Haar (`ε = 0`) specialization of `scrambledBasis_2kdesign_bound`. -/
theorem scrambledBasis_haar_bound {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    [DecidableEq dB] {k : ℕ} (hk : 1 ≤ k) {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1)
    (hAB : Fintype.card dA ≤ Fintype.card dB)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ≤
      1) (hlow : 2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4
      ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ≤ 1) :
    ∫ V : Matrix.unitaryGroup dB ℂ, traceNorm (projectedMoment (scrambledBipartiteState V.1 ψ) k -
      scroogeMoment ((pureStateProjector ψ).partialTraceRight) k)
      ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) ≤
      Real.sqrt (((Fintype.card dA : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ^ k
        * (4 * (k : ℝ) ^ 2 * (effDim4 ((pureStateProjector ψ).partialTraceRight))⁻¹) +
        18 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * (k.factorial : ℝ) ^ 2 *
          (k : ℝ) ^ 2 / (Fintype.card dB : ℝ)) +
      Real.sqrt (16 * (Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dB : ℝ) +
        32 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) +
      2 * (k : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) := by
  simpa using scrambledBasis_2kdesign_bound aestronglyMeasurable_haar_id hk
    (isRelativeUnitaryDesign_haarProb dB (2 * k)) hψ hAB hDB hsmall2k hlow

/-- Finite exact unitary `2k`-design (`Matrix.IsUnitaryDesign (2 * k) S`) specialization. -/
theorem scrambledBasis_exactDesign_bound {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    [DecidableEq dB] {k : ℕ} (hk : 1 ≤ k) {S : Finset (Matrix dB dB ℂ)}
    (hS : Matrix.IsUnitaryDesign (2 * k) S) {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1)
    (hAB : Fintype.card dA ≤ Fintype.card dB)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ≤
      1) (hlow : 2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4
      ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ≤ 1) :
    (S.card : ℝ)⁻¹ * ∑ V ∈ S, traceNorm (projectedMoment (scrambledBipartiteState V ψ) k -
      scroogeMoment ((pureStateProjector ψ).partialTraceRight) k) ≤
      Real.sqrt (((Fintype.card dA : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ^ k
        * (4 * (k : ℝ) ^ 2 * (effDim4 ((pureStateProjector ψ).partialTraceRight))⁻¹) +
        18 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * (k.factorial : ℝ) ^ 2 *
          (k : ℝ) ^ 2 / (Fintype.card dB : ℝ)) +
      Real.sqrt (16 * (Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dB : ℝ) +
        32 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) +
      2 * (k : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) := by
  obtain ⟨hSne, hSU, _⟩ := (Matrix.isUnitaryDesign_def (2 * k) S).mp hS
  have : Nonempty ↥S := hSne.coe_sort
  let μS : Measure ↥S := Measure.uniformOfFinset (Finset.univ : Finset ↥S)
  have hbd := scrambledBasis_2kdesign_bound (μ := μS) (U := fun v : ↥S ↦ ⟨v.1, hSU v.1 v.2⟩)
    continuous_subtype_val.aestronglyMeasurable hk (isRelativeUnitaryDesign_of_isUnitaryDesign hS)
    hψ hAB hDB hsmall2k hlow
  have heq : ∫ v : ↥S, traceNorm (projectedMoment (scrambledBipartiteState v.1 ψ) k -
        scroogeMoment ((pureStateProjector ψ).partialTraceRight) k) ∂μS =
      (S.card : ℝ)⁻¹ * ∑ V ∈ S, traceNorm (projectedMoment (scrambledBipartiteState V ψ) k -
        scroogeMoment ((pureStateProjector ψ).partialTraceRight) k) := by
    rw [show μS = Measure.uniformOfFinset (Finset.univ : Finset ↥S) from rfl,
      ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
      TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, Fintype.card_coe,
      Finset.sum_coe_sort S (fun V ↦ traceNorm (projectedMoment (scrambledBipartiteState V ψ) k -
        scroogeMoment ((pureStateProjector ψ).partialTraceRight) k))]
  rw [← heq]; simpa using hbd

/-- High-probability Markov tail bound on the trace distance. -/
theorem scrambledBasis_2kdesign_prob_bound {Ω dA dB : Type*} [MeasurableSpace Ω] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Matrix.unitaryGroup dB ℂ} (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {k : ℕ}
    (hk : 1 ≤ k) {ε δ : ℝ} (hdes : IsRelativeUnitaryDesign μ U (2 * k) ε) {ψ : dA × dB → ℂ}
    (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) (hAB : Fintype.card dA ≤ Fintype.card dB)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ≤
      1) (hlow : 2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4
      ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ≤ 1) (hδ : 0 < δ) :
    (μ {ω | δ < traceDist (projectedMoment (scrambledBipartiteState (U ω).1 ψ) k)
        (scroogeMoment ((pureStateProjector ψ).partialTraceRight) k)}).toReal ≤
      ((1 / 2 : ℝ) * (Real.sqrt (((Fintype.card dA : ℝ) *
          hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ^ k *
        (8 * ε + 4 * (k : ℝ) ^ 2 * (effDim4 ((pureStateProjector ψ).partialTraceRight))⁻¹) +
        2 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ε +
        18 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * (k.factorial : ℝ) ^ 2 *
          (k : ℝ) ^ 2 / (Fintype.card dB : ℝ)) +
      Real.sqrt (16 * ε * (1 + ε) + 16 * (Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dB : ℝ) +
        32 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) +
      2 * (k : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight))) / δ :=
  (markov_traceDist_bound (integrable_traceDist_scrambledProjected_sub_scrooge hU hψ k) hδ).trans
    (div_le_div_of_nonneg_right
      (scrambledBasis_2kdesign_traceDist_bound hU hk hdes hψ hAB hDB hsmall2k hlow) hδ.le)

end SpecializationsAndMarkov

/-! ### 3. Thermal Gibbs purification protocol (`Sec. III.C.1`, `App. E.1`) -/
section ThermalGibbsProtocol

/-- Thermal Gibbs purification `∑_r √(e^{-β E_r}/Z) |E_r⟩_A ⊗ |r⟩_{A'} ⊗ |φ_{B'}⟩_{B'}`. -/
def gibbsPurificationState {dA dB' : Type*} [Fintype dA] [DecidableEq dA] (HA : Matrix dA dA ℂ)
    (hHA : HA.IsHermitian) (β : ℝ) (φB' : dB' → ℂ) : dA × (dA × dB') → ℂ := fun p ↦
  (Real.sqrt (Real.exp (-β * hHA.eigenvalues p.2.1) /
    ∑ r : dA, Real.exp (-β * hHA.eigenvalues r)) : ℂ) *
    (hHA.eigenvectorUnitary : Matrix dA dA ℂ) p.1 p.2.1 * φB' p.2.2

theorem gibbsPurificationState_def {dA dB' : Type*} [Fintype dA] [DecidableEq dA]
    (HA : Matrix dA dA ℂ) (hHA : HA.IsHermitian) (β : ℝ) (φB' : dB' → ℂ) :
    gibbsPurificationState HA hHA β φB' = fun p ↦
      (Real.sqrt (Real.exp (-β * hHA.eigenvalues p.2.1) /
        ∑ r : dA, Real.exp (-β * hHA.eigenvalues r)) : ℂ) *
        (hHA.eigenvectorUnitary : Matrix dA dA ℂ) p.1 p.2.1 * φB' p.2.2 := by rfl

@[simp, grind =] theorem gibbsPurificationState_apply {dA dB' : Type*} [Fintype dA] [DecidableEq dA]
    (HA : Matrix dA dA ℂ) (hHA : HA.IsHermitian) (β : ℝ) (φB' : dB' → ℂ) (p : dA × (dA × dB')) :
    gibbsPurificationState HA hHA β φB' p =
      (Real.sqrt (Real.exp (-β * hHA.eigenvalues p.2.1) /
        ∑ r : dA, Real.exp (-β * hHA.eigenvalues r)) : ℂ) *
        (hHA.eigenvectorUnitary : Matrix dA dA ℂ) p.1 p.2.1 * φB' p.2.2 := by rfl

private lemma exp_neg_smul_eq_spectral {dA : Type*} [Fintype dA] [DecidableEq dA]
    (HA : Matrix dA dA ℂ) (hHA : HA.IsHermitian) (β : ℝ) :
    NormedSpace.exp (-(β • HA)) = (hHA.eigenvectorUnitary : Matrix dA dA ℂ) *
      Matrix.diagonal (fun r : dA ↦ (Real.exp (-β * hHA.eigenvalues r) : ℂ)) *
      (hHA.eigenvectorUnitary : Matrix dA dA ℂ)ᴴ := by
  let Uu := Unitary.toUnits hHA.eigenvectorUnitary
  have hUu_inv : ((Uu⁻¹ : (Matrix dA dA ℂ)ˣ) : Matrix dA dA ℂ) =
      (hHA.eigenvectorUnitary : Matrix dA dA ℂ)ᴴ := by
    change (star hHA.eigenvectorUnitary : Matrix dA dA ℂ) = _; simp [Matrix.star_eq_conjTranspose]
  have hspec : HA = (Uu : Matrix dA dA ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hHA.eigenvalues) *
      ((Uu⁻¹ : (Matrix dA dA ℂ)ˣ) : Matrix dA dA ℂ) := by
    rw [hUu_inv]; simpa [Uu, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hHA.spectral_theorem
  have harg : -(β • HA) = (Uu : Matrix dA dA ℂ) *
      Matrix.diagonal (fun r : dA ↦ (-β * hHA.eigenvalues r : ℂ)) *
      ((Uu⁻¹ : (Matrix dA dA ℂ)ˣ) : Matrix dA dA ℂ) := by
    conv_lhs => rw [hspec, ← neg_smul, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  rw [harg, Matrix.exp_units_conj, Matrix.exp_diagonal, hUu_inv]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- Normalization of `gibbsPurificationState`. -/
theorem norm_sq_gibbsPurificationState {dA dB' : Type*} [Fintype dA] [DecidableEq dA] [Nonempty dA]
    [Fintype dB'] (HA : Matrix dA dA ℂ) (hHA : HA.IsHermitian) (β : ℝ) {φB' : dB' → ℂ}
    (hφ : ∑ b' : dB', ‖φB' b'‖ ^ 2 = 1) :
    ∑ p : dA × (dA × dB'), ‖gibbsPurificationState HA hHA β φB' p‖ ^ 2 = 1 := by
  let Z : ℝ := ∑ r : dA, Real.exp (-β * hHA.eigenvalues r)
  have hZ : 0 < Z := Finset.sum_pos (fun r _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hUU : (hHA.eigenvectorUnitary : Matrix dA dA ℂ)ᴴ *
      (hHA.eigenvectorUnitary : Matrix dA dA ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hHA.eigenvectorUnitary
  have hU_col (r : dA) : ∑ a : dA, ‖(hHA.eigenvectorUnitary : Matrix dA dA ℂ) a r‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (congrFun (congrFun hUU r) r)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at hre
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hre
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
  calc ∑ r : dA, ∑ a : dA, ∑ b' : dB', ‖gibbsPurificationState HA hHA β φB' (a, (r, b'))‖ ^ 2
      = ∑ r : dA, (Real.exp (-β * hHA.eigenvalues r) / Z) *
          ((∑ a : dA, ‖(hHA.eigenvectorUnitary : Matrix dA dA ℂ) a r‖ ^ 2) *
            ∑ b' : dB', ‖φB' b'‖ ^ 2) := Finset.sum_congr rfl fun r _ ↦ by
        simp only [gibbsPurificationState_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
        rw [Real.sq_sqrt (div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦
          (Real.exp_pos _).le))]
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    _ = ∑ r : dA, Real.exp (-β * hHA.eigenvalues r) / Z :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hU_col r, hφ, mul_one, mul_one]
    _ = 1 := by rw [← Finset.sum_div, div_self hZ.ne']

/-- Partial tracing over `dA × dB'` recovers `Matrix.gibbsDensity HA β⁻¹`. -/
theorem partialTraceRight_gibbsPurificationState {dA dB' : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB'] (HA : Matrix dA dA ℂ) (hHA : HA.IsHermitian) (β : ℝ)
    {φB' : dB' → ℂ} (hφ : ∑ b' : dB', ‖φB' b'‖ ^ 2 = 1) :
    (pureStateProjector (gibbsPurificationState HA hHA β φB')).partialTraceRight =
      Matrix.gibbsDensity HA β⁻¹ := by
  let Z : ℝ := ∑ r : dA, Real.exp (-β * hHA.eigenvalues r)
  have hexp := exp_neg_smul_eq_spectral HA hHA β
  have htr : RCLike.re (NormedSpace.exp (-(β • HA))).trace = Z := by
    have hUU : (hHA.eigenvectorUnitary : Matrix dA dA ℂ)ᴴ *
        (hHA.eigenvectorUnitary : Matrix dA dA ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hHA.eigenvectorUnitary
    rw [hexp, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal,
      RCLike.re_to_complex, Complex.re_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Complex.ofReal_re _
  have hφ_sum : ∑ b' : dB', φB' b' * star (φB' b') = 1 := by
    simp [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, hφ]
  rw [Matrix.gibbsDensity_def, inv_inv, htr, hexp]; ext i j
  simp only [Matrix.partialTraceRight_apply, pureStateProjector_apply, Fintype.sum_prod_type,
    gibbsPurificationState_apply, Matrix.smul_apply, Complex.real_smul, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsq : ((Real.sqrt (Real.exp (-β * hHA.eigenvalues r) / Z) : ℂ) *
      star (Real.sqrt (Real.exp (-β * hHA.eigenvalues r) / Z) : ℂ)) =
      ((Z : ℂ)⁻¹ * (Real.exp (-β * hHA.eigenvalues r) : ℂ)) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt
      (div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)),
      div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  calc ∑ b' : dB', (Real.sqrt (Real.exp (-β * hHA.eigenvalues r) / Z) : ℂ) *
        (hHA.eigenvectorUnitary : Matrix dA dA ℂ) i r * φB' b' *
        star ((Real.sqrt (Real.exp (-β * hHA.eigenvalues r) / Z) : ℂ) *
          (hHA.eigenvectorUnitary : Matrix dA dA ℂ) j r * φB' b')
      = ((Z : ℂ)⁻¹ * (Real.exp (-β * hHA.eigenvalues r) : ℂ) *
          (hHA.eigenvectorUnitary : Matrix dA dA ℂ) i r *
          star ((hHA.eigenvectorUnitary : Matrix dA dA ℂ) j r)) *
          ∑ b' : dB', φB' b' * star (φB' b') := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [star_mul, star_mul, ← hsq]; ring
    _ = _ := by rw [hφ_sum, mul_one, Complex.ofReal_inv]; ring

/-- **Thermal Gibbs purification Scrooge `k`-design protocol (`arXiv:2601.00266v3`, Sec. III.C.1
and App. E.1).** -/
theorem scrambledBasis_gibbs_thermal_bound {Ω dA dB' : Type*} [MeasurableSpace Ω] [Fintype dA]
    [DecidableEq dA] [Nonempty dA] [Fintype dB'] [DecidableEq dB'] {HA : Matrix dA dA ℂ}
    (hHA : HA.IsHermitian) (β : ℝ) {φB' : dB' → ℂ} (hφ : ∑ b' : dB', ‖φB' b'‖ ^ 2 = 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Matrix.unitaryGroup (dA × dB') ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hdes : IsRelativeUnitaryDesign μ U (2 * k) ε)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card (dA × dB') : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm (Matrix.gibbsDensity HA β⁻¹) ≤ 1)
    (hlow : 2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 (Matrix.gibbsDensity HA β⁻¹) ^ 2 /
      hsNorm (Matrix.gibbsDensity HA β⁻¹) ^ 2) ≤ 1) :
    ∫ ω : Ω, traceDist (projectedMoment (scrambledBipartiteState (U ω).1
          (gibbsPurificationState HA hHA β φB')) k)
          (scroogeMoment (Matrix.gibbsDensity HA β⁻¹) k) ∂μ ≤
      (1 / 2 : ℝ) * (Real.sqrt (((Fintype.card dA : ℝ) *
          hsNorm (Matrix.gibbsDensity HA β⁻¹) ^ 2) ^ k *
        (8 * ε + 4 * (k : ℝ) ^ 2 * (effDim4 (Matrix.gibbsDensity HA β⁻¹))⁻¹) +
        2 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ε +
        18 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
          (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / (Fintype.card (dA × dB') : ℝ)) +
      Real.sqrt (16 * ε * (1 + ε) + 16 * (Nat.choose (2 * k) 2 : ℝ) /
        (Fintype.card (dA × dB') : ℝ) +
        32 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm (Matrix.gibbsDensity HA β⁻¹) ^ 2) +
      2 * (k : ℝ) * hsNorm (Matrix.gibbsDensity HA β⁻¹)) := by
  have hnorm := norm_sq_gibbsPurificationState HA hHA β hφ
  have hpt := partialTraceRight_gibbsPurificationState HA hHA β hφ
  obtain ⟨_, ⟨_, hb'⟩⟩ := nonempty_of_unit_bipartite hnorm; have : Nonempty dB' := ⟨hb'⟩
  have hAB : Fintype.card dA ≤ Fintype.card (dA × dB') := by
    rw [Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  simpa only [hpt] using scrambledBasis_2kdesign_traceDist_bound hU hk hdes hnorm hAB hDB
    (by simpa only [hpt] using hsmall2k) (by simpa only [hpt] using hlow)

/-- Infinite-temperature (`β = 0`) specialization of `scrambledBasis_gibbs_thermal_bound`. -/
theorem scrambledBasis_gibbs_infTemp_bound {Ω dA dB' : Type*} [MeasurableSpace Ω] [Fintype dA]
    [DecidableEq dA] [Nonempty dA] [Fintype dB'] [DecidableEq dB'] {HA : Matrix dA dA ℂ}
    (hHA : HA.IsHermitian) {φB' : dB' → ℂ} (hφ : ∑ b' : dB', ‖φB' b'‖ ^ 2 = 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Matrix.unitaryGroup (dA × dB') ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hdes : IsRelativeUnitaryDesign μ U (2 * k) ε)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card (dA × dB') : ℝ))
    (hDA : 2 * (Nat.choose (2 * k) 2 : ℝ) ≤ Real.sqrt (Fintype.card dA : ℝ)) :
    ∫ ω : Ω, traceDist (projectedMoment (scrambledBipartiteState (U ω).1
          (gibbsPurificationState HA hHA 0 φB')) k) (Matrix.haarStateMoment dA k) ∂μ ≤
      (1 / 2 : ℝ) * (Real.sqrt (8 * ε + 4 * (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) +
        2 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ε +
        18 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
          (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / (Fintype.card (dA × dB') : ℝ)) +
      Real.sqrt (16 * ε * (1 + ε) + 16 * (Nat.choose (2 * k) 2 : ℝ) /
        (Fintype.card (dA × dB') : ℝ) +
        32 * (Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dA : ℝ)) +
      2 * (k : ℝ) / Real.sqrt (Fintype.card dA : ℝ)) := by
  have hDA_pos : (0 : ℝ) < (Fintype.card dA : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hhs_eq : hsNorm (Matrix.gibbsDensity HA (0 : ℝ)⁻¹) =
      (Real.sqrt (Fintype.card dA : ℝ))⁻¹ := by
    rw [hsNorm_def, schattenNorm_two_gibbsDensity_inv_zero HA,
      show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by ring, Real.sqrt_eq_rpow, ← Real.rpow_neg hDA_pos.le]
    congr 1; ring
  have h4_eq : Matrix.schattenNorm 4 (Matrix.gibbsDensity HA (0 : ℝ)⁻¹) ^ 2 /
      hsNorm (Matrix.gibbsDensity HA (0 : ℝ)⁻¹) ^ 2 = (Real.sqrt (Fintype.card dA : ℝ))⁻¹ := by
    rw [hsNorm_def, schattenNorm_four_gibbsDensity_inv_zero,
      schattenNorm_two_gibbsDensity_inv_zero, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hDA_pos.le, ← Real.rpow_mul hDA_pos.le, ← Real.rpow_sub hDA_pos,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hDA_pos.le]; congr 1; norm_num
  have heff_eq : effDim4 (Matrix.gibbsDensity HA (0 : ℝ)⁻¹) = (Fintype.card dA : ℝ) := by
    rw [effDim4_def, hsNorm_def, effDim4_gibbsDensity_inv_zero]
  have hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm (Matrix.gibbsDensity HA (0 : ℝ)⁻¹) ≤ 1 :=
    by rw [hhs_eq, ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr hDA_pos)]; exact hDA
  have hlow : 2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4
      (Matrix.gibbsDensity HA (0 : ℝ)⁻¹) ^ 2 /
      hsNorm (Matrix.gibbsDensity HA (0 : ℝ)⁻¹) ^ 2) ≤ 1 := by
    rw [h4_eq, ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr hDA_pos)]
    have hch : (Nat.choose k 2 : ℝ) ≤ (Nat.choose (2 * k) 2 : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose 2 (by omega))
    linarith
  have hbd := scrambledBasis_gibbs_thermal_bound hHA 0 hφ hU hk hdes hDB hsmall2k hlow
  have hsc : scroogeMoment (Matrix.gibbsDensity HA (0 : ℝ)⁻¹) k = Matrix.haarStateMoment dA k := by
    rw [gibbsDensity_inv_zero, scroogeMoment_inv_card_smul_one k]
  have hhs2 : hsNorm (Matrix.gibbsDensity HA (0 : ℝ)⁻¹) ^ 2 = (Fintype.card dA : ℝ)⁻¹ := by
    rw [hhs_eq, inv_pow, Real.sq_sqrt hDA_pos.le]
  rw [hsc, hhs2, heff_eq, mul_inv_cancel₀ hDA_pos.ne', one_pow, one_mul, hhs_eq] at hbd
  simpa only [← div_eq_mul_inv, add_assoc] using hbd

/-- **Local Pauli Hamiltonian Gaussian-spectrum regime (`arXiv:2601.00266v3`, Sec. III.C.1,
App. E.1 Eqs. (2340)–(2358)).** -/
theorem thermalGibbs_pauli_gaussian_regime {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {ab : ι → (J → ZMod 2) × (J → ZMod 2)} (hinj : Function.Injective ab)
    (hne : ∀ m, ab m ≠ (0, 0)) {c : ι → ℝ} (hc : ∀ m, |c m| ≤ 1)
    {α : ℝ} (hα : 0 < α) (hcard : (Fintype.card ι : ℝ) ≤ α * (Fintype.card J : ℝ))
    (hΔne : spectralVariance (∑ m : ι, (c m : ℂ) • qubitPauliString (ab m).1 (ab m).2) ≠ 0)
    {r β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ r * criticalInvTemp (Fintype.card J) (Real.sqrt
      (spectralVariance (∑ m : ι, (c m : ℂ) • qubitPauliString (ab m).1 (ab m).2)))) (hr : r < 1) :
    let HA := ∑ m : ι, (c m : ℂ) • qubitPauliString (ab m).1 (ab m).2
    let Δ := Real.sqrt (spectralVariance HA)
    HA.IsHermitian ∧ spectralMean HA = 0 ∧ spectralVariance HA ≤ α * (Fintype.card J : ℝ) ∧
    Real.sqrt (Real.log 2 / (4 * α)) ≤ criticalInvTemp (Fintype.card J) Δ ∧
    gaussianEffDim4 ((2 : ℝ) ^ Fintype.card J) Δ β =
      (2 : ℝ) ^ Fintype.card J * Real.exp (-4 * β ^ 2 * Δ ^ 2) ∧
    gaussianSchattenNorm ((2 : ℝ) ^ Fintype.card J) Δ β 4 /
      gaussianSchattenNorm ((2 : ℝ) ^ Fintype.card J) Δ β 2 ≤
      Real.exp (-(1 - r ^ 2) * (Fintype.card J : ℝ) / 4 * Real.log 2) ∧
    (0 < Fintype.card J → gaussianSchattenNorm ((2 : ℝ) ^ Fintype.card J) Δ β 4 /
      gaussianSchattenNorm ((2 : ℝ) ^ Fintype.card J) Δ β 2 < 1) := by
  obtain ⟨hHerm, hMean, _, hVar_card⟩ := qubitPauliHamiltonian_spectral_moments hinj hne hc
  set HA := ∑ m : ι, (c m : ℂ) • qubitPauliString (ab m).1 (ab m).2
  set Δ := Real.sqrt (spectralVariance HA)
  have hΔ2 : Δ ^ 2 = spectralVariance HA := Real.sq_sqrt (spectralVariance_nonneg hHerm)
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔne (by rw [← hΔ2, h0, zero_pow two_ne_zero])
  refine ⟨hHerm, hMean, hVar_card.trans hcard,
    le_criticalInvTemp_of_linear_variance hΔ_ne hα (hΔ2.symm ▸ hVar_card.trans hcard),
    gaussianEffDim4_eq (by positivity) Δ β,
    gaussianSchattenNorm_four_div_two_le_exp (Fintype.card J) Δ r hβ0 hβ, fun hJ ↦ ?_⟩
  have hcrit_pos : 0 < criticalInvTemp (Fintype.card J) Δ := by
    rw [criticalInvTemp_def]
    exact Real.sqrt_pos.mpr (mul_pos (div_pos (Nat.cast_pos.mpr hJ)
      (mul_pos (by norm_num) (sq_pos_of_ne_zero hΔ_ne))) (Real.log_pos one_lt_two))
  exact gaussianSchattenNorm_four_div_two_lt_one (Fintype.card J) Δ hβ0
    (hβ.trans_lt (mul_lt_of_lt_one_left hcrit_pos hr))

end ThermalGibbsProtocol

/-! ### 4. Concrete non-maximally-mixed intended-domain witness -/
section Witness

private lemma isHermitian_diagonal_real {d : Type*} [DecidableEq d] (f : d → ℝ) :
    (Matrix.diagonal fun i ↦ (f i : ℂ)).IsHermitian := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

private lemma exp_neg_smul_diagonal_real {d : Type*} [Fintype d] [DecidableEq d]
    (β : ℝ) (f : d → ℝ) :
    NormedSpace.exp (-(β • Matrix.diagonal fun i ↦ (f i : ℂ))) =
      Matrix.diagonal fun i ↦ (Real.exp (-β * f i) : ℂ) := by
  rw [show -(β • Matrix.diagonal fun i ↦ (f i : ℂ)) =
      Matrix.diagonal fun i ↦ ((-β * f i : ℝ) : ℂ) by
    ext i j; by_cases hij : i = j <;> [(subst hij; simp [Complex.real_smul]);
      simp [Matrix.diagonal_apply_ne _ hij]], Matrix.exp_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

private lemma re_trace_diagonal_fin2 {m : ℕ} (a b : ℝ) :
    (Matrix.diagonal fun p : Fin 2 × Fin m ↦ if p.1 = 0 then (a : ℂ) else (b : ℂ)).trace.re =
      (m : ℝ) * (a + b) := by
  rw [Matrix.trace_diagonal, Complex.re_sum, Fintype.sum_prod_type]
  simp only [apply_ite Complex.re, Complex.ofReal_re, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]; ring

/-- Concrete non-degenerate intended-domain witness (`dA = Fin 2 × Fin 500`, `dB' = Fin 500000`,
`β = 1 / 10`, `k = 2`, `ε = 1 / 100000000`). -/
theorem scrambledBasis_witness :
    ∃ (dA dB' : Type) (_ : Fintype dA) (_ : DecidableEq dA) (_ : Nonempty dA)
      (_ : Fintype dB') (_ : DecidableEq dB') (_ : Nonempty dB')
      (HA : Matrix dA dA ℂ) (hHA : HA.IsHermitian) (β : ℝ) (φB' : dB' → ℂ)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (U : Ω → Matrix.unitaryGroup (dA × dB') ℂ) (k : ℕ) (ε : ℝ),
      0 < β ∧ 0 < ε ∧ 1 ≤ k ∧ AEStronglyMeasurable (fun ω ↦ (U ω).1) μ ∧
      (∑ b' : dB', ‖φB' b'‖ ^ 2 = 1) ∧
      Matrix.gibbsDensity HA β⁻¹ ≠ (Fintype.card dA : ℝ)⁻¹ • (1 : Matrix dA dA ℂ) ∧
      IsRelativeUnitaryDesign μ U (2 * k) ε ∧ Fintype.card dA ≤ Fintype.card (dA × dB') ∧
      4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card (dA × dB') : ℝ) ∧
      2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm (Matrix.gibbsDensity HA β⁻¹) ≤ 1 ∧
      2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 (Matrix.gibbsDensity HA β⁻¹) ^ 2 /
        hsNorm (Matrix.gibbsDensity HA β⁻¹) ^ 2) ≤ 1 ∧
      ∫ ω : Ω, traceDist (projectedMoment (scrambledBipartiteState (U ω).1
          (gibbsPurificationState HA hHA β φB')) k)
        (scroogeMoment (Matrix.gibbsDensity HA β⁻¹) k) ∂μ < 1 ∧
      (μ {ω | (99 / 100 : ℝ) < traceDist (projectedMoment (scrambledBipartiteState (U ω).1
          (gibbsPurificationState HA hHA β φB')) k)
        (scroogeMoment (Matrix.gibbsDensity HA β⁻¹) k)}).toReal < 1 := by
  let dA := Fin 2 × Fin 500; let dB' := Fin 500000
  let fH : dA → ℝ := fun p ↦ if p.1 = 0 then 0 else 1
  let HA : Matrix dA dA ℂ := Matrix.diagonal fun p ↦ (fH p : ℂ)
  have hHA : HA.IsHermitian := isHermitian_diagonal_real fH
  let β : ℝ := 1 / 10; let φB' : dB' → ℂ := fun b' ↦ if b' = 0 then 1 else 0
  let Ω := Matrix.unitaryGroup (dA × dB') ℂ; let μ := TauCeti.haarProb Ω
  let U : Ω → Matrix.unitaryGroup (dA × dB') ℂ := fun V ↦ V; let k : ℕ := 2; let ε : ℝ := 1e-8
  have hφ : ∑ b' : dB', ‖φB' b'‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (0 : dB') (fun b _ hb ↦ by simp [φB', hb])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [φB']
  have hdes : IsRelativeUnitaryDesign μ U (2 * k) ε := (isRelativeUnitaryDesign_iff _ _ _ _).mpr
    (isRelativeOperatorApprox_self (posSemidef_ensembleMoment
      (integrable_tensorPower_scrambledBipartiteState aestronglyMeasurable_haar_id _ _))
      (by norm_num [ε]))
  have hcardA : Fintype.card dA = 1000 := by simp [dA]
  have hcardB : Fintype.card (dA × dB') = 500000000 := by simp [dA, dB']
  have hDAk : Matrix.symSubspaceDim (Fintype.card dA) k = 500500 := by
    have hfac := Matrix.factorial_mul_symSubspaceDim (Fintype.card dA) k; rw [hcardA] at hfac ⊢
    change 2 * Matrix.symSubspaceDim 1000 2 = ∏ i ∈ Finset.range 2, (1000 + i) at hfac
    rw [Finset.prod_range_succ, Finset.prod_range_one] at hfac; dsimp only [k]; omega
  have hch4 : Nat.choose (2 * k) 2 = 6 := by decide
  have hch2 : Nat.choose k 2 = 1 := by decide
  let e : ℝ := Real.exp (-β)
  have hexp_eq : NormedSpace.exp (-(β • HA)) =
      Matrix.diagonal fun p : dA ↦ if p.1 = 0 then ((1 : ℝ) : ℂ) else (e : ℂ) := by
    rw [exp_neg_smul_diagonal_real]; refine congrArg Matrix.diagonal (funext fun p ↦ ?_)
    by_cases hp : p.1 = 0 <;> simp only [fH, hp, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]; rfl
  have he_pos : 0 < e := Real.exp_pos (-β)
  have he_lo : (9 / 10 : ℝ) ≤ e := by
    have := Real.add_one_le_exp (-β); dsimp only [β] at *; linarith
  have he_hi : e ≤ 10 / 11 := by
    have h1 : (11 / 10 : ℝ) ≤ Real.exp β := by
      have := Real.add_one_le_exp β; dsimp only [β] at *; linarith
    rw [show e = (Real.exp β)⁻¹ from Real.exp_neg β]
    exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  have hZ_eq : RCLike.re (NormedSpace.exp (-(β • HA))).trace = 500 * (1 + e) := by
    rw [hexp_eq, RCLike.re_to_complex]; exact (re_trace_diagonal_fin2 1 e).trans (by norm_num)
  have hZ_pos : 0 < 500 * (1 + e) := by linarith
  have hne_mm : Matrix.gibbsDensity HA β⁻¹ ≠ (Fintype.card dA : ℝ)⁻¹ • (1 : Matrix dA dA ℂ) := by
    intro heq; rw [Matrix.gibbsDensity_def, inv_inv, hZ_eq, hexp_eq] at heq
    have h00 := congrFun (congrFun heq (0, 0)) (0, 0)
    have h10 := congrFun (congrFun heq (1, 0)) (1, 0)
    simp only [Matrix.smul_apply, Complex.real_smul, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one] at h00 h10
    have hc := congrArg Complex.re (h00.trans h10.symm)
    simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hc
    exact absurd (mul_left_cancel₀ (inv_ne_zero hZ_pos.ne') hc) (by linarith)
  let σA := Matrix.gibbsDensity HA β⁻¹
  have hσA_dm : σA.IsDensityMatrix := hHA.isDensityMatrix_gibbsDensity β⁻¹
  have hdiag_pow (n : ℕ) : σA ^ n = Matrix.diagonal fun p : dA ↦
      if p.1 = 0 then (((500 * (1 + e))⁻¹ ^ n : ℝ) : ℂ)
      else ((((500 * (1 + e))⁻¹ * e) ^ n : ℝ) : ℂ) := by
    rw [show σA = (500 * (1 + e))⁻¹ • Matrix.diagonal fun p : dA ↦
        if p.1 = 0 then ((1 : ℝ) : ℂ) else (e : ℂ) by
      dsimp only [σA]; rw [Matrix.gibbsDensity_def, inv_inv, hZ_eq, hexp_eq],
      smul_pow, Matrix.diagonal_pow]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Complex.real_smul,
        Pi.pow_apply]; split_ifs <;> push_cast <;> ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hhs2_eq : hsNorm σA ^ 2 = (1 + e ^ 2) / (500 * (1 + e) ^ 2) := by
    rw [hsNorm_sq_of_isHermitian hσA_dm.isHermitian, ← sq, hdiag_pow 2, re_trace_diagonal_fin2]
    field_simp [hZ_pos.ne']; ring
  have hhs2_ub : hsNorm σA ^ 2 ≤ 1 / 980 := by
    rw [hhs2_eq]
    have hnum : 1 + e ^ 2 ≤ 1 + (10 / 11 : ℝ) ^ 2 := by
      linarith [pow_le_pow_left₀ he_pos.le he_hi 2]
    have hden : 500 * (19 / 10 : ℝ) ^ 2 ≤ 500 * (1 + e) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) 2) (by norm_num)
    exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)
  have hhs2_lb : (1 / 1000 : ℝ) ≤ hsNorm σA ^ 2 := by
    have h1 := one_le_card_mul_hsNorm_sq hσA_dm; rw [hcardA] at h1; norm_num at h1; linarith
  have hhs_ub : hsNorm σA ≤ 1 / 31 := (Real.sqrt_sq (hsNorm_nonneg σA)).symm.trans_le
    ((Real.sqrt_le_sqrt (hhs2_ub.trans (by norm_num))).trans_eq (Real.sqrt_sq (by norm_num)))
  have h4_eq : Matrix.schattenNorm 4 σA ^ 4 = (1 + e ^ 4) / (500 ^ 3 * (1 + e) ^ 4) := by
    rw [schattenNorm_four_pow_four_of_posSemidef hσA_dm.posSemidef, hdiag_pow 4,
      re_trace_diagonal_fin2]; field_simp [hZ_pos.ne']; ring
  have h4_ub : Matrix.schattenNorm 4 σA ^ 4 ≤ 2 / (500 ^ 3 * (19 / 10 : ℝ) ^ 4) := by
    rw [h4_eq]
    have he4 : 1 + e ^ 4 ≤ 2 := by
      linarith [(pow_le_one₀ he_pos.le (by linarith : e ≤ 1) : e ^ 4 ≤ 1)]
    have hden : (500 : ℝ) ^ 3 * (19 / 10 : ℝ) ^ 4 ≤ 500 ^ 3 * (1 + e) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) 4) (by positivity)
    exact div_le_div₀ (by positivity) he4 (by positivity) hden
  have hden_lb : (1 / 1000 : ℝ) ^ 2 ≤ hsNorm σA ^ 4 := by
    rw [show hsNorm σA ^ 4 = (hsNorm σA ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by norm_num) hhs2_lb 2
  have heff_ub : (effDim4 σA)⁻¹ ≤ 1 / 814 := by
    rw [inv_effDim4_eq]
    exact (div_le_div₀ (by positivity) h4_ub (by norm_num : (0 : ℝ) < (1 / 1000 : ℝ) ^ 2)
      hden_lb).trans (by norm_num)
  have hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ≤ 1 := by
    rw [hch4]; push_cast; linarith
  have hlow : 2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) ≤ 1 := by
    rw [hch2]; push_cast
    have hsq : (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) ^ 2 ≤ 1 / 814 := by
      rw [show (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) ^ 2 = (effDim4 σA)⁻¹ by
        rw [inv_effDim4_eq]; ring]; exact heff_ub
    have hr : Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2 ≤ 1 / 28 :=
      (Real.sqrt_sq (by positivity)).symm.trans_le
        ((Real.sqrt_le_sqrt (hsq.trans (by norm_num))).trans_eq (Real.sqrt_sq (by norm_num)))
    linarith
  have hnorm_gibbs := norm_sq_gibbsPurificationState HA hHA β hφ
  have hpt_gibbs := partialTraceRight_gibbsPurificationState HA hHA β hφ
  have hAB : Fintype.card dA ≤ Fintype.card (dA × dB') := by omega
  have hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card (dA × dB') : ℝ) := by
    rw [hch4, hcardB]; norm_num
  have hbd := scrambledBasis_gibbs_thermal_bound hHA β hφ aestronglyMeasurable_haar_id
    (by decide : 1 ≤ k) hdes hDB hsmall2k hlow
  have hpr := (markov_traceDist_bound (integrable_traceDist_scrambledProjected_sub_scrooge
    aestronglyMeasurable_haar_id hnorm_gibbs k) (by norm_num : (0 : ℝ) < 99 / 100)).trans
    (div_le_div_of_nonneg_right (by simpa only [hpt_gibbs] using hbd) (by norm_num))
  have hs1 : Real.sqrt (((Fintype.card dA : ℝ) * hsNorm σA ^ 2) ^ k *
      (8 * ε + 4 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹) +
      2 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ε +
      18 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
        (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / (Fintype.card (dA × dB') : ℝ)) < 57 / 100 := by
    rw [hDAk, hcardA, hcardB]
    have hP_ub : ((1000 : ℝ) * hsNorm σA ^ 2) ^ k ≤ (1000 / 980 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hfac1 : 8 * ε + 4 * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹ ≤ 8 * ε + 16 * (1 / 814) := by
      dsimp only [k]; norm_num; linarith [heff_ub]
    have hterm1 := mul_le_mul hP_ub hfac1 (by have := effDim4_nonneg σA; positivity) (by positivity)
    exact (Real.sqrt_lt' (by norm_num)).mpr (by
      dsimp only [k, ε] at hterm1 ⊢; rw [Nat.factorial_two]; norm_num at hterm1 ⊢; linarith)
  have hs2 : Real.sqrt (16 * ε * (1 + ε) +
      16 * (Nat.choose (2 * k) 2 : ℝ) / (Fintype.card (dA × dB') : ℝ) +
      32 * (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA ^ 2) < 45 / 100 := by
    rw [hch4, hcardB]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by dsimp only [ε]; norm_num; linarith)
  have h3 : 2 * (k : ℝ) * hsNorm σA ≤ 4 / 31 := by dsimp only [k]; linarith
  have htd_lt : ∫ ω : Ω, traceDist (projectedMoment (scrambledBipartiteState (U ω).1
      (gibbsPurificationState HA hHA β φB')) k) (scroogeMoment σA k) ∂μ < 6 / 10 := by
    have hbd' : _ ≤ (1 / 2 : ℝ) * _ := hbd
    dsimp only [Ω, μ, U, σA] at hbd' hs1 hs2 h3 ⊢; linarith
  refine ⟨dA, dB', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, HA, hHA, β, φB', Ω, inferInstance, μ, inferInstance, U, k, ε,
    by norm_num [β], by norm_num [ε], by decide, aestronglyMeasurable_haar_id, hφ, hne_mm,
    hdes, hAB, hDB, hsmall2k, hlow, htd_lt.trans (by norm_num), ?_⟩
  simp only [hpt_gibbs] at hpr; dsimp only [σA] at hs1 hs2 h3
  exact hpr.trans_lt (by rw [div_lt_one (by norm_num)]; linarith)

end Witness

end Papers.arxiv_2601_00266
