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

public import Papers.arxiv_2601_00266.Defs
public import Papers.arxiv_2601_00266.ScroogeMomentProperties
public import Papers.arxiv_2601_00266.UnnormScroogeOutcomes

import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
import Papers.arxiv_2601_00266.MomentApprox
import Papers.arxiv_2601_00266.ScroogeApprox
import Papers.arxiv_2601_00266.UnnormScroogeMean
import Papers.arxiv_2601_00266.UnnormScroogeVariance
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Generalized Scrooge Approximation for Exact and Unnormalized Scrooge Generators

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, App. D lines 1589–1620 and 1760–1800):
* `projens_approxScrooge_unnormalized_bound`: `lemma:projens_approxScrooge` bounding the expected
  trace distance between the projected `k`-th moment of the unnormalized Scrooge generator
  `unnormScroogeGen σ` and `generalizedScroogeMoment σ k`, using the v3 variance factor
  `(k^{k+2} D_A^{k-1} / D_B) (1 + (4^k / k^2) D_A^2 D_B ‖σ‖₂²)`.
* `projectedMoment_smul_ofReal_nonneg`: quadratic scaling homogeneity of `projectedMoment` under
  real nonnegative state rescaling.
* `projens_approxScrooge2_repaired`: `lemma:projens_approxScrooge2` comparing the exact and
  unnormalized Scrooge expectations of `traceNorm (projectedMoment Ψ k - M)`, using the v3 bound
  with `Real.sqrt` on `(D ‖σ‖₂² - 1) / (D + 1)`.

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): App. D, lines 1589–1620
(`lemma:projens_approxScrooge`, where v3 fixed the `D_B` factor to
`1 + (4^k / k^2) D_A^2 D_B ‖σ‖₂²` with prefactor `k^{k+2} D_A^{k-1} / D_B`) and lines
1760–1800 (`lemma:projens_approxScrooge2`, where v3 restored `Real.sqrt` on
`(D ‖σ‖₂² - 1) / (D + 1)`).
-/

public section
noncomputable section

open MeasureTheory Metric TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

/-! ### 1. Unnormalized Scrooge projected-ensemble approximation (`lemma:projens_approxScrooge`) -/

section UnnormScroogeProjectedApprox
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

private lemma two_mul_factorial_le_four_pow_mul_factorial_mul_pow :
    ∀ k : ℕ, (2 * k).factorial ≤ 4 ^ k * k.factorial * k ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := two_mul_factorial_le_four_pow_mul_factorial_mul_pow k
    have hstep : (2 * (k + 1)).factorial =
        (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, Nat.factorial_succ, Nat.factorial_succ]; ring
    have hfac : (2 * k + 2) * (2 * k + 1) ≤ 4 * (k + 1) * (k + 1) := by nlinarith
    have hpow : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    calc (2 * (k + 1)).factorial
        ≤ (4 * (k + 1) * (k + 1)) * (4 ^ k * k.factorial * k ^ k) := by
          rw [hstep]; exact Nat.mul_le_mul hfac ih
      _ ≤ (4 * (k + 1) * (k + 1)) * (4 ^ k * k.factorial * (k + 1) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
      _ = 4 ^ (k + 1) * (k + 1).factorial * (k + 1) ^ (k + 1) := by
          rw [Nat.factorial_succ, pow_succ, pow_succ]; ring

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hprod : Real.exp x * (1 - x) ≤ 1 := by
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos x]

private lemma traceNorm_projectedMoment_unnormScrooge_le
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) (k : ℕ)
    (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :
    traceNorm (projectedMoment (unnormScroogeGen σ φ.val.ofLp) k) ≤
      scroogeWeight σ φ.val.ofLp := by
  rw [traceNorm_of_posSemidef (posSemidef_projectedMoment _ k)]
  simp only [projectedMoment_def, Matrix.trace_sum, Matrix.trace_smul, trace_tensorPower,
    trace_condBlockProjector, smul_eq_mul, Complex.re_sum]
  have hle_z (z : dB) : ((projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z : ℂ) ^ (1 - (k : ℤ)) *
      (projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z : ℂ) ^ k).re ≤
      projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z := by
    rcases eq_or_ne (projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z) 0 with hz0 | hzne
    · cases k with
      | zero => simp [hz0]
      | succ m =>
        rw [hz0, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero m), mul_zero, Complex.zero_re]
    · rw [← zpow_natCast _ k, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hzne),
        show (1 - (k : ℤ)) + (k : ℤ) = 1 by ring, zpow_one, Complex.ofReal_re]
  refine (Finset.sum_le_sum fun z _ ↦ hle_z z).trans_eq ?_
  rw [sum_projOutcomeProb]; simp only [unnormScroogeGen_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    ← Finset.mul_sum, ← scroogeOverlap_eq_norm_sq_scroogeDistortVec hσ, scroogeWeight_def]

private lemma integrable_traceNorm_projectedMoment_sub_const
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) (k : ℕ)
    (M : Matrix (Fin k → dA) (Fin k → dA) ℂ) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      traceNorm (projectedMoment (unnormScroogeGen σ φ.val.ofLp) k - M))
      (uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))) := by
  refine ((integrable_of_continuous_sphere (continuous_scroogeWeight σ)).add
    (integrable_const (traceNorm M))).mono'
    (continuous_traceNorm.comp_aestronglyMeasurable <|
      aestronglyMeasurable_matrix_of_entries fun I J ↦
        ((measurable_projectedMoment_entry σ k I J).sub measurable_const).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun φ ↦ ?_)
  rw [Real.norm_of_nonneg (traceNorm_nonneg _), sub_eq_add_neg]
  exact (traceNorm_add_le _ _).trans (by
    rw [traceNorm_neg]; dsimp only [Pi.add_apply]
    linarith [traceNorm_projectedMoment_unnormScrooge_le hσ k φ])

private lemma integral_add_const2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (c₁ c₂ : ℝ) :
    ∫ ω, (a ω + b ω + c₁ + c₂) ∂μ = (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) + c₁ + c₂ := by
  have h1 : ∫ ω, (a ω + b ω + c₁ + c₂) ∂μ = (∫ ω, (a ω + b ω + c₁) ∂μ) + ∫ _ω, c₂ ∂μ :=
    integral_add ((ha.add hb).add (integrable_const c₁)) (integrable_const c₂)
  have h2 : ∫ ω, (a ω + b ω + c₁) ∂μ = (∫ ω, (a ω + b ω) ∂μ) + ∫ _ω, c₁ ∂μ :=
    integral_add (ha.add hb) (integrable_const c₁)
  rw [h1, h2, integral_add ha hb, integral_const, integral_const, probReal_univ, one_smul,
    one_smul]

/-- Trace-distance bound for the projected ensemble of `unnormScroogeGen σ`
(`arXiv:2601.00266v3`, App. D `lemma:projens_approxScrooge`, `main_v8.tex:1589-1620`,
where v3 fixed the `(4^k / k^2) D_A^2 D_B ‖σ‖₂²` and `k^{k+2} D_A^{k-1} / D_B` factors). -/
theorem projens_approxScrooge_unnormalized_bound {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.IsDensityMatrix) {k : ℕ}
    (hk : 1 ≤ k)
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        traceNorm (projectedMoment (unnormScroogeGen σ φ.val.ofLp) k -
          generalizedScroogeMoment σ k)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) ≤
      2 * Real.sqrt (((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
          (Fintype.card dB : ℝ)) *
        (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) * (Fintype.card dA : ℝ) ^ 2 *
          (Fintype.card dB : ℝ) * hsNorm σ ^ 2)) +
        6 * (k : ℝ) * ∑ z : dB,
          (σ.partialTraceLeft z z).re * hsNorm (normalizedCondMixedBlock σ z) := by
  let ⟨⟨a₀, b₀⟩⟩ := hσ.nonempty; let _ : Nonempty dA := ⟨a₀⟩; let _ : Nonempty dB := ⟨b₀⟩
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  let q : dB → ℝ := fun z ↦ (σ.partialTraceLeft z z).re
  let P (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :=
    projectedMoment (unnormScroogeGen σ φ.val.ofLp) k
  let Y (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :=
    unnormalizedProjectedMoment q (unnormScroogeGen σ φ.val.ofLp) k
  let M := unnormScroogeProxyMean σ k
  let Stilde : Matrix (Fin k → dA) (Fin k → dA) ℂ :=
    ∑ z : dB, (σ.partialTraceLeft z z) •
      unnormalizedScroogeMoment (normalizedCondMixedBlock σ z) k
  let S := generalizedScroogeMoment σ k
  have hsum_q : ∑ z : dB, q z = 1 := sum_partialTraceLeft_re hσ
  have hq_nn (z : dB) : 0 ≤ q z := (partialTraceLeft_diag_nonneg hσ.posSemidef z).1
  have hb1 : ∃ z : dB, 0 < q z := by
    by_contra! hle
    have h0 : ∑ z : dB, q z ≤ 0 := Finset.sum_nonpos fun z _ ↦ hle z
    linarith [hsum_q]
  obtain ⟨b₁, hb₁⟩ := hb1
  have hint_PS : Integrable (fun φ ↦ traceNorm (P φ - S)) μS :=
    integrable_traceNorm_projectedMoment_sub_const hσ.posSemidef k S
  have hint_PY : Integrable (fun φ ↦ traceNorm (P φ - Y φ)) μS := by
    have hY_cont : Continuous (fun φ ↦ traceNorm (Y φ)) :=
      continuous_traceNorm.comp <| continuous_pi fun I ↦ continuous_pi fun J ↦
        continuous_unnormalizedProjectedMoment_entry q σ k I J
    refine ((integrable_of_continuous_sphere (continuous_scroogeWeight σ)).add
      (integrable_of_continuous_sphere hY_cont)).mono'
      (continuous_traceNorm.comp_aestronglyMeasurable <|
        aestronglyMeasurable_matrix_of_entries fun I J ↦
          ((measurable_projectedMoment_entry σ k I J).sub
            (continuous_unnormalizedProjectedMoment_entry q σ k I
              J).measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun φ ↦ ?_)
    rw [Real.norm_of_nonneg (traceNorm_nonneg _), sub_eq_add_neg]
    exact (traceNorm_add_le _ _).trans (by
      rw [traceNorm_neg]; dsimp only [Pi.add_apply]
      linarith [traceNorm_projectedMoment_unnormScrooge_le hσ.posSemidef k φ])
  have hint_YM : Integrable (fun φ ↦ traceNorm (Y φ - M)) μS :=
    integrable_of_continuous_sphere <| continuous_traceNorm.comp <|
      continuous_pi fun I ↦ continuous_pi fun J ↦
        (continuous_unnormalizedProjectedMoment_entry q σ k I J).sub continuous_const
  have htri_pt (φ) : traceNorm (P φ - S) ≤
      traceNorm (P φ - Y φ) + traceNorm (Y φ - M) + traceNorm (M - Stilde) +
        traceNorm (Stilde - S) := by
    calc traceNorm (P φ - S)
        = traceNorm ((P φ - Y φ) + (Y φ - M) + (M - Stilde) + (Stilde - S)) := by
          congr 1; abel
      _ ≤ traceNorm ((P φ - Y φ) + (Y φ - M) + (M - Stilde)) + traceNorm (Stilde - S) :=
          traceNorm_add_le _ _
      _ ≤ traceNorm ((P φ - Y φ) + (Y φ - M)) + traceNorm (M - Stilde) +
            traceNorm (Stilde - S) := by
          linarith [traceNorm_add_le (P φ - Y φ + (Y φ - M)) (M - Stilde)]
      _ ≤ _ := by linarith [traceNorm_add_le (P φ - Y φ) (Y φ - M)]
  have h1 : ∫ φ, traceNorm (P φ - Y φ) ∂μS ≤
      3 * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) := by
    refine (integral_traceNorm_projectedMoment_sub_unnormalized_unnormScrooge_le hσ.posSemidef
      hk hsmall).trans ?_
    exact mul_le_mul_of_nonneg_right (by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      linarith) (Finset.sum_nonneg fun z _ ↦ mul_nonneg (hq_nn z) (hsNorm_nonneg _))
  have h4 : traceNorm (Stilde - S) ≤
      2 * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) := by
    have hsub : Stilde - S = ∑ z : dB, (q z : ℂ) •
        (unnormalizedScroogeMoment (normalizedCondMixedBlock σ z) k -
          scroogeMoment (normalizedCondMixedBlock σ z) k) := by
      simp only [Stilde, S, generalizedScroogeMoment_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hz := partialTraceLeft_diag_nonneg hσ.posSemidef z
      rw [show σ.partialTraceLeft z z = (q z : ℂ) from Complex.ext rfl hz.2, smul_sub]
    rw [hsub, Finset.mul_sum]
    refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
    rcases eq_or_lt_of_le (hq_nn z) with hz0 | hzpos
    · rw [← hz0, Complex.ofReal_zero, zero_smul, traceNorm_zero, zero_mul, mul_zero]
    · rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hzpos.le, traceNorm_sub_comm]
      have hsc := traceNorm_scroogeMoment_sub_unnormalized_le
        (isDensityMatrix_normalizedCondMixedBlock hσ.posSemidef hzpos) (hsmall z)
      nlinarith [hzpos]
  have hk_sq_le_dA : (k : ℝ) ^ 2 ≤
      (Fintype.card dA : ℝ) * ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ b₁)) ^ 2 := by
    have h1d := one_le_card_mul_hsNorm_sq
      (isDensityMatrix_normalizedCondMixedBlock hσ.posSemidef hb₁)
    have := mul_le_mul_of_nonneg_left h1d (sq_nonneg (k : ℝ))
    linarith [show (k : ℝ) ^ 2 * ((Fintype.card dA : ℝ) *
        hsNorm (normalizedCondMixedBlock σ b₁) ^ 2) =
      (Fintype.card dA : ℝ) * ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ b₁)) ^ 2 by ring]
  have hk_dA : (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
      (Fintype.card dA : ℝ) ^ k ≤
      1 + (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) := by
    have hDpos : (0 : ℝ) < (Fintype.card dA : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_hs : (k : ℝ) * hsNorm (normalizedCondMixedBlock σ b₁) ≤ 1 / 4 := by
      nlinarith [hsmall b₁, hsNorm_nonneg (normalizedCondMixedBlock σ b₁)]
    have hk_hs_sq : ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ b₁)) ^ 2 ≤ 1 / 16 := by
      have hnn : 0 ≤ (k : ℝ) * hsNorm (normalizedCondMixedBlock σ b₁) :=
        mul_nonneg (Nat.cast_nonneg _) (hsNorm_nonneg _)
      exact (pow_le_pow_left₀ hnn hk_hs 2).trans_eq (by norm_num)
    have hx_le : (Nat.choose k 2 : ℝ) / (Fintype.card dA : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hDpos]
      have hch : (2 * Nat.choose k 2 : ℝ) ≤ (k : ℝ) ^ 2 := by
        exact_mod_cast two_mul_choose_two_le_sq_nat k
      have hk_le_half : (k : ℝ) ^ 2 ≤ (Fintype.card dA : ℝ) := by
        nlinarith [hk_sq_le_dA, hDpos]
      linarith
    have hexp := factorial_mul_symSubspaceDim_div_pow_le_exp (D := Fintype.card dA)
      Fintype.card_pos k
    have h2x := exp_sub_one_le_two_mul (by positivity) hx_le
    have hch2 : 2 * ((Nat.choose k 2 : ℝ) / (Fintype.card dA : ℝ)) ≤
        (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hDpos]
      exact_mod_cast two_mul_choose_two_le_sq_nat k
    linarith
  have h3 : traceNorm (M - Stilde) ≤
      (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) := by
    let c : ℝ := (Fintype.card dB : ℝ) ^ k * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
      (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ)
    have hM_c : M - Stilde = ((c - 1 : ℝ) : ℂ) • Stilde := by
      have hm := unnormScroogeProxyMean_eq hσ.posSemidef k
      change unnormScroogeProxyMean σ k - Stilde = _
      rw [hm, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      congr 2; simp only [c, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_natCast]
    have hc_ge : 1 ≤ c := by
      have hden : (0 : ℝ) < (k.factorial *
          Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
          (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k))
      have hc_eq : c = ((Fintype.card dB : ℝ) ^ k *
          (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)) /
          (k.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ) := by
        dsimp only [c]; field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      rw [hc_eq, one_le_div hden]
      have hnat : k.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) k ≤
          Fintype.card dB ^ k * (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k) := by
        rw [Matrix.factorial_mul_symSubspaceDim, Matrix.factorial_mul_symSubspaceDim,
          Fintype.card_prod]
        have hpow : Fintype.card dB ^ k = ∏ _j ∈ Finset.range k, Fintype.card dB := by
          rw [Finset.prod_const, Finset.card_range]
        rw [hpow, ← Finset.prod_mul_distrib]
        have : 1 ≤ Fintype.card dB := Fintype.card_pos
        gcongr with j _
        nlinarith
      exact_mod_cast hnat
    have hc_sub : c - 1 ≤ (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) := by
      have hc_le : c ≤ (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
          (Fintype.card dA : ℝ) ^ k := by
        have hfac : ((Fintype.card (dA × dB) : ℝ) ^ k) /
            (k.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ) ≤ 1 := by
          rw [div_le_one (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
            (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k)))]
          exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim (Fintype.card (dA × dB)) k
        have hc_prod : c = (((Fintype.card (dA × dB) : ℝ) ^ k) /
            (k.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ)) *
            ((k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
              (Fintype.card dA : ℝ) ^ k) := by
          dsimp only [c]; rw [Fintype.card_prod, Nat.cast_mul, mul_pow]
          field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
            (pow_ne_zero k ((Nat.cast_pos (α := ℝ)).mpr Fintype.card_pos).ne')]
        rw [hc_prod]
        exact mul_le_of_le_one_left (by positivity) hfac
      linarith
    have hSt_tn : traceNorm Stilde ≤ 2 := by
      have hS_tn : traceNorm S = 1 := traceNorm_generalizedScroogeMoment hσ k
      have hsum_sm : ∑ z : dB, q z * (2 * (k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) ≤ 1 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        calc ∑ z : dB, q z * (2 * (k : ℝ) * hsNorm (normalizedCondMixedBlock σ z))
            ≤ ∑ z : dB, q z * 1 := Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
              (by nlinarith [hsmall z, hsNorm_nonneg (normalizedCondMixedBlock σ z)]) (hq_nn z)
          _ = 1 := by simp [hsum_q]
      have hsum_eq : 2 * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) ≤ 1 := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun z _ ↦ ?_).trans hsum_sm
        exact le_of_eq (by ring)
      have := traceNorm_add_le (Stilde - S) S; rw [sub_add_cancel] at this
      linarith
    have hk2_le : (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) ≤
        (1 / 4 : ℝ) * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) := by
      have hDpos : (0 : ℝ) < (Fintype.card dA : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hz_pt (z : dB) (hzpos : 0 < q z) : (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) ≤
          (1 / 4 : ℝ) * (k : ℝ) * hsNorm (normalizedCondMixedBlock σ z) := by
        rw [div_le_iff₀ hDpos]
        have hd := isDensityMatrix_normalizedCondMixedBlock hσ.posSemidef hzpos
        have h1d := one_le_card_mul_hsNorm_sq hd
        have hk_hs : (k : ℝ) * hsNorm (normalizedCondMixedBlock σ z) ≤ 1 / 4 := by
          nlinarith [hsmall z, hsNorm_nonneg (normalizedCondMixedBlock σ z)]
        have hsq_z : (k : ℝ) ^ 2 ≤ (Fintype.card dA : ℝ) *
            ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left h1d (sq_nonneg (k : ℝ))
          linarith [show (k : ℝ) ^ 2 * ((Fintype.card dA : ℝ) *
              hsNorm (normalizedCondMixedBlock σ z) ^ 2) =
            (Fintype.card dA : ℝ) * ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) ^ 2 by ring]
        have hmul_z : (Fintype.card dA : ℝ) *
            ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) ^ 2 ≤
            (Fintype.card dA : ℝ) * ((1 / 4 : ℝ) * (k : ℝ) *
              hsNorm (normalizedCondMixedBlock σ z)) := by
          refine mul_le_mul_of_nonneg_left ?_ hDpos.le
          have hk_nn : 0 ≤ (k : ℝ) * hsNorm (normalizedCondMixedBlock σ z) :=
            mul_nonneg (Nat.cast_nonneg _) (hsNorm_nonneg _)
          calc ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) ^ 2
              = ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) *
                  ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) := sq _
            _ ≤ (1 / 4 : ℝ) * ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) :=
                mul_le_mul_of_nonneg_right hk_hs hk_nn
            _ = _ := by ring
        linarith
      calc (k : ℝ) ^ 2 / (Fintype.card dA : ℝ)
          = ∑ z : dB, q z * ((k : ℝ) ^ 2 / (Fintype.card dA : ℝ)) := by
            rw [← Finset.sum_mul, hsum_q, one_mul]
        _ ≤ ∑ z : dB, q z * ((1 / 4 : ℝ) * (k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) :=
            Finset.sum_le_sum fun z _ ↦ by
              rcases eq_or_lt_of_le (hq_nn z) with hz0 | hzpos
              · simp [← hz0]
              · exact mul_le_mul_of_nonneg_left (hz_pt z hzpos) hzpos.le
        _ = (1 / 4 : ℝ) * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hM_c, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [traceNorm_nonneg Stilde,
      Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) ↦
        mul_nonneg (hq_nn z) (hsNorm_nonneg (normalizedCondMixedBlock σ z))]
  have h2 : ∫ φ, traceNorm (Y φ - M) ∂μS ≤
      2 * Real.sqrt (((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
          (Fintype.card dB : ℝ)) *
        (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) * (Fintype.card dA : ℝ) ^ 2 *
          (Fintype.card dB : ℝ) * hsNorm σ ^ 2)) := by
    let f : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 → ℝ := fun φ ↦ hsNorm (Y φ - M)
    have hf_cont : Continuous f := by
      have hsq : Continuous (fun φ ↦ f φ ^ 2) := by
        have hpt_sq (φ) : f φ ^ 2 = ((Y φ - M) * (Y φ - M)).trace.re :=
          hsNorm_sq_of_isHermitian <| (isHermitian_unnormalizedProjectedMoment q
            (unnormScroogeGen σ φ.val.ofLp) k).sub (isHermitian_unnormScroogeProxyMean σ k)
        rw [funext hpt_sq]; refine Complex.continuous_re.comp ?_
        change Continuous fun φ ↦ ∑ I, ∑ J, (Y φ I J - M I J) * (Y φ J I - M J I)
        exact continuous_finsetSum _ fun I _ ↦ continuous_finsetSum _ fun J _ ↦
          ((continuous_unnormalizedProjectedMoment_entry q σ k I J).sub continuous_const).mul
            ((continuous_unnormalizedProjectedMoment_entry q σ k J I).sub continuous_const)
      have hf_eq : f = fun φ ↦ Real.sqrt (f φ ^ 2) :=
        funext fun φ ↦ (Real.sqrt_sq (hsNorm_nonneg _)).symm
      rw [hf_eq]; exact Real.continuous_sqrt.comp hsq
    have hcs : (∫ φ, f φ ∂μS) ^ 2 ≤ ∫ φ, f φ ^ 2 ∂μS := sq_integral_le_integral_sq_sphere hf_cont
    have hsym_tn (φ) : traceNorm (Y φ - M) ≤
        Real.sqrt (Matrix.symSubspaceDim (Fintype.card dA) k) * f φ := by
      refine traceNorm_le_sqrt_symSubspaceDim_mul_hsNorm (by
        rw [mul_sub, symSubspaceProj_mul_unnormalizedProjectedMoment,
          symSubspaceProj_mul_unnormScroogeProxyMean])
    have htr_cs : ∫ φ, traceNorm (Y φ - M) ∂μS ≤
        Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ∫ φ, f φ ^ 2 ∂μS) := by
      calc ∫ φ, traceNorm (Y φ - M) ∂μS
          ≤ ∫ φ, Real.sqrt (Matrix.symSubspaceDim (Fintype.card dA) k) * f φ ∂μS :=
            integral_mono hint_YM
              ((integrable_of_continuous_sphere hf_cont).const_mul _) hsym_tn
        _ = Real.sqrt (Matrix.symSubspaceDim (Fintype.card dA) k) *
              Real.sqrt ((∫ φ, f φ ∂μS) ^ 2) := by
            rw [integral_const_mul, Real.sqrt_sq (integral_nonneg fun _ ↦ hsNorm_nonneg _)]
        _ ≤ _ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcs) (Real.sqrt_nonneg _)
    refine htr_cs.trans ?_
    have hdA_le : (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) ≤
        2 * (Fintype.card dA : ℝ) ^ k / (k.factorial : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk_hs : (k : ℝ) * hsNorm (normalizedCondMixedBlock σ b₁) ≤ 1 / 4 := by
        nlinarith [hsmall b₁, hsNorm_nonneg (normalizedCondMixedBlock σ b₁)]
      have hk_hs_sq : ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ b₁)) ^ 2 ≤ 1 / 16 := by
        have hnn : 0 ≤ (k : ℝ) * hsNorm (normalizedCondMixedBlock σ b₁) :=
          mul_nonneg (Nat.cast_nonneg _) (hsNorm_nonneg _)
        exact (pow_le_pow_left₀ hnn hk_hs 2).trans_eq (by norm_num)
      have hk2_1 : (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
        nlinarith [hk_sq_le_dA, (Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos (α := dA))]
      have hrat : (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) ≤
          2 * (Fintype.card dA : ℝ) ^ k := by
        rw [div_le_iff₀ (pow_pos ((Nat.cast_pos (α := ℝ)).mpr Fintype.card_pos) k)] at hk_dA
        nlinarith [pow_pos ((Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos (α := dA))) k]
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_comm]
      exact hrat
    have h2k_le : (((2 * k).factorial - k.factorial ^ 2 : ℕ) : ℝ) ≤
        (4 : ℝ) ^ k * (k.factorial : ℝ) * (k : ℝ) ^ k := by
      have hle : (2 * k).factorial - k.factorial ^ 2 ≤ 4 ^ k * k.factorial * k ^ k :=
        (Nat.sub_le _ _).trans (two_mul_factorial_le_four_pow_mul_factorial_mul_pow k)
      exact_mod_cast hle
    have hprod_le : (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ∫ φ, f φ ^ 2 ∂μS ≤
        4 * (((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) / (Fintype.card dB : ℝ)) *
          (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) * (Fintype.card dA : ℝ) ^ 2 *
            (Fintype.card dB : ℝ) * hsNorm σ ^ 2)) := by
      have hvar_hs := integral_hsNorm_unnormalizedProjectedMoment_sub_proxyMean_sq_le_hsNorm
        hσ.posSemidef k
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hDB_ne : (Fintype.card dB : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_pos (α := dB)).ne'
      have hLHS : (2 * (Fintype.card dA : ℝ) ^ k / (k.factorial : ℝ)) *
            ((((4 : ℝ) ^ k * (k.factorial : ℝ) * (k : ℝ) ^ k) *
              (Fintype.card dA : ℝ) * hsNorm σ ^ 2)) =
          2 * ((4 : ℝ) ^ k * (k : ℝ) ^ k * (Fintype.card dA : ℝ) ^ (k + 1) *
            hsNorm σ ^ 2) := by
        rw [pow_succ (Fintype.card dA : ℝ) k]
        calc (2 * (Fintype.card dA : ℝ) ^ k / (k.factorial : ℝ)) *
              ((((4 : ℝ) ^ k * (k.factorial : ℝ) * (k : ℝ) ^ k) *
                (Fintype.card dA : ℝ) * hsNorm σ ^ 2))
            = ((k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)) *
                (2 * ((4 : ℝ) ^ k * (k : ℝ) ^ k *
                  ((Fintype.card dA : ℝ) ^ k * (Fintype.card dA : ℝ)) * hsNorm σ ^ 2)) := by
              rw [div_eq_mul_inv]; ring
          _ = _ := by rw [inv_mul_cancel₀ hkfac_ne, one_mul]
      have hRHS : ((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
            (Fintype.card dB : ℝ)) *
            (((4 : ℝ) ^ k / (k : ℝ) ^ 2) * (Fintype.card dA : ℝ) ^ 2 *
              (Fintype.card dB : ℝ) * hsNorm σ ^ 2) =
          (4 : ℝ) ^ k * (k : ℝ) ^ k * (Fintype.card dA : ℝ) ^ (k + 1) * hsNorm σ ^ 2 := by
        have hDA_pow : (Fintype.card dA : ℝ) ^ (k + 1) =
            (Fintype.card dA : ℝ) ^ (k - 1) * (Fintype.card dA : ℝ) ^ 2 :=
          (congrArg (fun n : ℕ ↦ (Fintype.card dA : ℝ) ^ n)
            (by omega : k + 1 = k - 1 + 2)).trans (pow_add (Fintype.card dA : ℝ) (k - 1) 2)
        rw [pow_add (k : ℝ) k 2, hDA_pow]
        calc (((k : ℝ) ^ k * (k : ℝ) ^ 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
                (Fintype.card dB : ℝ)) *
              (((4 : ℝ) ^ k / (k : ℝ) ^ 2) * (Fintype.card dA : ℝ) ^ 2 *
                (Fintype.card dB : ℝ) * hsNorm σ ^ 2)
            = ((Fintype.card dB : ℝ)⁻¹ * (Fintype.card dB : ℝ)) *
                (((k : ℝ) ^ 2)⁻¹ * (k : ℝ) ^ 2) *
                ((4 : ℝ) ^ k * (k : ℝ) ^ k *
                  ((Fintype.card dA : ℝ) ^ (k - 1) * (Fintype.card dA : ℝ) ^ 2) *
                  hsNorm σ ^ 2) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          _ = _ := by
              rw [inv_mul_cancel₀ hDB_ne, inv_mul_cancel₀ (pow_ne_zero 2 hk_ne),
                one_mul, one_mul]
      calc (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ∫ φ, f φ ^ 2 ∂μS
          ≤ (2 * (Fintype.card dA : ℝ) ^ k / (k.factorial : ℝ)) *
              ((((4 : ℝ) ^ k * (k.factorial : ℝ) * (k : ℝ) ^ k) *
                (Fintype.card dA : ℝ) * hsNorm σ ^ 2)) := by
            refine mul_le_mul hdA_le (hvar_hs.trans ?_) (integral_nonneg fun _ ↦ sq_nonneg _)
              (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2k_le (Nat.cast_nonneg _)) (sq_nonneg _)
        _ = 2 * ((4 : ℝ) ^ k * (k : ℝ) ^ k * (Fintype.card dA : ℝ) ^ (k + 1) *
              hsNorm σ ^ 2) := hLHS
        _ ≤ 4 * (((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
                (Fintype.card dB : ℝ)) *
              (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) * (Fintype.card dA : ℝ) ^ 2 *
                (Fintype.card dB : ℝ) * hsNorm σ ^ 2)) := by
            have hP_nn : 0 ≤ (k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
                (Fintype.card dB : ℝ) := by positivity
            have hT_nn : 0 ≤ (4 : ℝ) ^ k * (k : ℝ) ^ k * (Fintype.card dA : ℝ) ^ (k + 1) *
                hsNorm σ ^ 2 := by positivity
            have hdist : 4 * (((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
                  (Fintype.card dB : ℝ)) *
                (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) * (Fintype.card dA : ℝ) ^ 2 *
                  (Fintype.card dB : ℝ) * hsNorm σ ^ 2)) =
                4 * ((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
                  (Fintype.card dB : ℝ)) +
                4 * ((4 : ℝ) ^ k * (k : ℝ) ^ k * (Fintype.card dA : ℝ) ^ (k + 1) *
                  hsNorm σ ^ 2) := by
              rw [← hRHS]; ring
            linarith
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)], ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hprod_le
  have hint_rhs : Integrable (fun φ ↦ traceNorm (P φ - Y φ) + traceNorm (Y φ - M) +
      traceNorm (M - Stilde) + traceNorm (Stilde - S)) μS :=
    ((hint_PY.add hint_YM).add (integrable_const _)).add (integrable_const _)
  refine (integral_mono hint_PS hint_rhs htri_pt).trans ?_
  rw [integral_add_const2 hint_PY hint_YM (traceNorm (M - Stilde)) (traceNorm (Stilde - S))]
  linarith

end UnnormScroogeProjectedApprox

/-! ### 2. Exact vs unnormalized Scrooge expectation (`lemma:projens_approxScrooge2`) -/

section ExactVsUnnormScroogeExpectation

/-- Positive-scalar quadratic homogeneity of `projectedMoment` for all `k : ℕ`. -/
theorem projectedMoment_smul_ofReal_nonneg {dA dB : Type*} [Fintype dA] [Fintype dB] {r : ℝ}
    (hr : 0 ≤ r) (ψ : dA × dB → ℂ) (k : ℕ) :
    projectedMoment ((r : ℂ) • ψ) k = ((r ^ 2 : ℝ) : ℂ) • projectedMoment ψ k := by
  rw [projectedMoment_def, projectedMoment_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun zB _ ↦ ?_
  have hp : projOutcomeProb ((r : ℂ) • ψ) zB = r ^ 2 * projOutcomeProb ψ zB := by
    simp only [projOutcomeProb_def, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr, mul_pow, ← Finset.mul_sum]
  have hblk : condBlockProjector ((r : ℂ) • ψ) zB =
      ((r ^ 2 : ℝ) : ℂ) • condBlockProjector ψ zB := by
    ext iA jA
    simp only [condBlockProjector_apply, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_apply, Complex.ofReal_pow]; ring
  rw [hp, hblk, tensorPower_smul, smul_smul]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · cases k with
    | zero => simp
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  · rcases eq_or_ne (projOutcomeProb ψ zB) 0 with hp0 | hpne
    · cases k with
      | zero => simp [hp0]
      | succ m =>
        have hblk0 : condBlockProjector ψ zB = 0 := by
          rw [projOutcomeProb_def] at hp0
          have hall (iA : dA) : ψ (iA, zB) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hp0 iA (Finset.mem_univ iA)
          ext iA jA; simp [condBlockProjector_apply, hall]
        rw [hblk0]
        have htp0 : tensorPower (m + 1) (0 : Matrix dA dA ℂ) = 0 := by
          ext I J; simp [tensorPower_apply, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1)))]
        simp [htp0]
    · rw [smul_smul (a₁ := ((r ^ 2 : ℝ) : ℂ))]; congr 1
      have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hrpos.ne'
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_zpow]
      congr 1
      rw [mul_zpow, ← zpow_natCast (r ^ 2) k]
      calc (r ^ 2) ^ (1 - (k : ℤ)) * projOutcomeProb ψ zB ^ (1 - (k : ℤ)) * (r ^ 2) ^ (k : ℤ)
          = ((r ^ 2) ^ (k : ℤ) * (r ^ 2) ^ (1 - (k : ℤ))) *
              projOutcomeProb ψ zB ^ (1 - (k : ℤ)) := by ring
        _ = r ^ 2 * projOutcomeProb ψ zB ^ (1 - (k : ℤ)) := by
            rw [← zpow_add₀ hr2_ne, show (k : ℤ) + (1 - (k : ℤ)) = 1 by ring, zpow_one]

/-- Comparison between exact and unnormalized Scrooge expectations of
`traceNorm (projectedMoment Ψ k - M)` (`arXiv:2601.00266v3`, App. D
`lemma:projens_approxScrooge2`, `main_v8.tex:1760-1800`, where v3 restored `Real.sqrt` on
`(D ‖σ‖₂² - 1) / (D + 1)`). -/
theorem projens_approxScrooge2_repaired {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    [DecidableEq dB] {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.IsDensityMatrix) (k : ℕ)
    (M : Matrix (Fin k → dA) (Fin k → dA) ℂ) :
    |(∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
          scroogeWeight σ φ.val.ofLp *
            traceNorm (projectedMoment (scroogeState σ φ.val.ofLp) k - M)
          ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))) -
        (∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
          traceNorm (projectedMoment (unnormScroogeGen σ φ.val.ofLp) k - M)
          ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)))| ≤
      Real.sqrt (((Fintype.card (dA × dB) : ℝ) * hsNorm σ ^ 2 - 1) /
        ((Fintype.card (dA × dB) : ℝ) + 1)) * traceNorm M := by
  have : Nonempty (dA × dB) := hσ.nonempty
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  let X (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) : ℝ := scroogeWeight σ φ.val.ofLp
  let K (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :=
    projectedMoment (unnormScroogeGen σ φ.val.ofLp) k
  have hK_eq (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :
      X φ * traceNorm (projectedMoment (scroogeState σ φ.val.ofLp) k - M) =
        traceNorm (K φ - (X φ : ℂ) • M) := by
    by_cases hφ : scroogeOverlap σ φ.val.ofLp = 0
    · have hX0 : X φ = 0 := by simp [X, scroogeWeight_def, hφ]
      have hv0 : unnormScroogeGen σ φ.val.ofLp = 0 := by
        have hsum := scroogeOverlap_eq_norm_sq_scroogeDistortVec hσ.posSemidef φ.val.ofLp
        rw [hφ] at hsum; ext p; rw [unnormScroogeGen_apply]
        have hp0 : scroogeDistortVec σ φ.val.ofLp p = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum.symm p
            (Finset.mem_univ p)
        rw [hp0, mul_zero]; rfl
      have hK0 : K φ = 0 := by
        simpa [K, hv0] using
          projectedMoment_smul_ofReal_nonneg (le_refl (0 : ℝ)) (0 : dA × dB → ℂ) k
      rw [hX0, hK0, zero_mul, Complex.ofReal_zero, zero_smul, zero_sub, traceNorm_neg,
        traceNorm_zero]
    · have hov_pos : 0 < scroogeOverlap σ φ.val.ofLp :=
        lt_of_le_of_ne (scroogeOverlap_nonneg hσ.posSemidef _) (Ne.symm hφ)
      have hX_nn : 0 ≤ X φ := scroogeWeight_nonneg hσ.posSemidef _
      have hun_eq : unnormScroogeGen σ φ.val.ofLp =
          (Real.sqrt (X φ) : ℂ) • scroogeState σ φ.val.ofLp := by
        ext p
        rw [unnormScroogeGen_apply, Pi.smul_apply, scroogeState_apply, smul_eq_mul, ← mul_assoc]
        congr 1
        dsimp only [X]
        rw [scroogeWeight_def, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_assoc,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hov_pos).ne', Complex.ofReal_one, mul_one]
      have hK_smul : K φ = (X φ : ℂ) • projectedMoment (scroogeState σ φ.val.ofLp) k := by
        dsimp only [K]
        rw [hun_eq, projectedMoment_smul_ofReal_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hX_nn]
      rw [hK_smul, ← smul_sub, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hX_nn]
  have hint1 : Integrable (fun φ ↦ traceNorm (K φ - (X φ : ℂ) • M)) μS := by
    refine ((integrable_of_continuous_sphere (continuous_scroogeWeight σ)).add
      ((integrable_of_continuous_sphere (continuous_scroogeWeight σ)).mul_const
        (traceNorm M))).mono'
      (continuous_traceNorm.comp_aestronglyMeasurable <|
        aestronglyMeasurable_matrix_of_entries fun I J ↦
          ((measurable_projectedMoment_entry σ k I J).sub <|
            ((Complex.continuous_ofReal.comp (continuous_scroogeWeight σ)).measurable).mul
              measurable_const).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun φ ↦ ?_)
    rw [Real.norm_of_nonneg (traceNorm_nonneg _), sub_eq_add_neg]
    refine (traceNorm_add_le _ _).trans ?_
    rw [traceNorm_neg, traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (scroogeWeight_nonneg hσ.posSemidef _)]
    dsimp only [Pi.add_apply]
    linarith [traceNorm_projectedMoment_unnormScrooge_le hσ.posSemidef k φ]
  have hint2 : Integrable (fun φ ↦ traceNorm (K φ - M)) μS :=
    integrable_traceNorm_projectedMoment_sub_const hσ.posSemidef k M
  have hdiff_pt (φ) : |traceNorm (K φ - (X φ : ℂ) • M) - traceNorm (K φ - M)| ≤
      |1 - X φ| * traceNorm M := by
    have h1 := traceNorm_add_le (K φ - (X φ : ℂ) • M - (K φ - M)) (K φ - M)
    rw [sub_add_cancel] at h1
    have h2 := traceNorm_add_le (K φ - M - (K φ - (X φ : ℂ) • M)) (K φ - (X φ : ℂ) • M)
    rw [sub_add_cancel] at h2
    have hsub_M : K φ - (X φ : ℂ) • M - (K φ - M) = ((1 - X φ : ℝ) : ℂ) • M := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
    have hle : traceNorm (K φ - (X φ : ℂ) • M) - traceNorm (K φ - M) ≤
        traceNorm (((1 - X φ : ℝ) : ℂ) • M) := by rw [hsub_M] at h1; linarith
    have hge : traceNorm (K φ - M) - traceNorm (K φ - (X φ : ℂ) • M) ≤
        traceNorm (((1 - X φ : ℝ) : ℂ) • M) := by
      rw [traceNorm_sub_comm (K φ - M) (K φ - (X φ : ℂ) • M), hsub_M] at h2
      linarith
    refine (abs_sub_le_iff.mpr ⟨hle, hge⟩).trans_eq ?_
    rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hcs : ∫ φ, |1 - X φ| ∂μS ≤ Real.sqrt (∫ φ, (1 - X φ) ^ 2 ∂μS) := by
    have hg_cont : Continuous (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦ |1 - X φ|) :=
      continuous_abs.comp (continuous_const.sub (continuous_scroogeWeight σ))
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]
    refine Real.sqrt_le_sqrt ((sq_integral_le_integral_sq_sphere hg_cont).trans_eq ?_)
    congr 1; funext φ; exact sq_abs (1 - X φ)
  have hrew : (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      scroogeWeight σ φ.val.ofLp * traceNorm (projectedMoment (scroogeState σ φ.val.ofLp) k - M)) =
      fun φ ↦ traceNorm (K φ - (X φ : ℂ) • M) := funext hK_eq
  rw [hrew]
  calc |(∫ φ, traceNorm (K φ - (X φ : ℂ) • M) ∂μS) - ∫ φ, traceNorm (K φ - M) ∂μS|
      = |∫ φ, (traceNorm (K φ - (X φ : ℂ) • M) - traceNorm (K φ - M)) ∂μS| := by
        rw [integral_sub hint1 hint2]
    _ ≤ ∫ φ, |traceNorm (K φ - (X φ : ℂ) • M) - traceNorm (K φ - M)| ∂μS := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun φ ↦ traceNorm (K φ - (X φ : ℂ) • M) - traceNorm (K φ - M))
    _ ≤ ∫ φ, |1 - X φ| * traceNorm M ∂μS :=
        integral_mono (hint1.sub hint2).abs
          ((integrable_of_continuous_sphere (continuous_abs.comp
            (continuous_const.sub (continuous_scroogeWeight σ)))).mul_const _) hdiff_pt
    _ = (∫ φ, |1 - X φ| ∂μS) * traceNorm M := integral_mul_const _ _
    _ ≤ _ := by
        rw [← integral_one_sub_scroogeWeight_sq hσ]
        exact mul_le_mul_of_nonneg_right hcs (traceNorm_nonneg M)

end ExactVsUnnormScroogeExpectation

end Papers.arxiv_2601_00266
