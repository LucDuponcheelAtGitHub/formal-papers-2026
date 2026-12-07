module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet M. Elbir, Abdulkadir Celik, Asmaa
   Abdallah, Ahmed M. Eltawil, "Boosting Spectral Efficiency via Spatial Path Index Modulation
   in RIS-Aided mMIMO", arXiv:2603.12619 (v1), https://arxiv.org/abs/2603.12619v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianLogDetExt
public import PaperLib.InformationTheory.Entropy.ComplexGaussian
public import Papers.arxiv_2603_12619.ChannelAndBeamforming
public import Papers.arxiv_2603_12619.SystemModel

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.Prod

/-!
# Multi-User SPIM Spectral Efficiency, Channel Acquisition, and RIS SDR Equivalence

Formalization of Section V (*Extension to Multi-User Scenario*) and Appendix C (*Proof of
Lemma 3*) of Ahmet M. Elbir, Abdulkadir Celik, Asmaa Abdallah, and Ahmed M.
Eltawil, *"Boosting Spectral Efficiency via Spatial Path Index Modulation in RIS-Aided mMIMO"*
(`arXiv:2603.12619v1`).

## Main declarations

- **Multi-user signal model and SINR**: `HasCombinerConstantModulus`,
  `sum_normSq_eq_one_of_hasCombinerConstantModulus`, `integral_normSq_combiner_noise_eq`,
  `muReceivedSignal`, `muBasebandSignal`, `muBasebandSignal_eq_signal_add_iui_add_noise`,
  `muSINR`, `muGamma`, `muSINR_nonneg`, `one_le_muGamma`, `muGamma_pos`.
- **Multi-user spectral efficiency and Gaussian-mixture bounds**: `seSPIMMU`, `muAPMMI`,
  `muSpatialMIIntegrand`, `muSpatialMIIntegrand_eq_logb_div`, `muSpatialMI`,
  `muSpatialMI_eq_integral_sub`, `muSpatialMI_ge_lowerBound`,
  `muTotalMIBound_add_bias_eq_seSPIMMU`, `seSPIMMU_le_total_mi_sub_bias`, `seSPIMMU_one_eq`.
- **Multi-user uplink channels, pilots, and beamformers**: `muUplinkChannelBR`,
  `muUplinkChannelRU`, `muStackedChannelRU`, `muStackedPilotVec`, `muPilotBasisMatrix`,
  `muCollectedPilots`, `muStackedChannelRU_mulVec`, `muCollectedPilots_col_eq_sum`,
  `muDictionaryBS`, `muBlockSelectionMatrix`,
  `hasConstantModulus_muDictionaryBS_mul_blockSelection`, `muReceiverTopK_spec`.
- **Multi-user RIS design and SDR equivalence**: `muRISVectorAsWritten`,
  `muRISVectorAsWritten_apply`, `muRISVectorRepaired`, `muRISVectorRepaired_apply`,
  `muRISQuadMatrix`, `muRISQuadMatrix_def`, `muRIS_quadForm_eq_normSq`,
  `muRIS_trace_outer_eq_quadForm`, `MURSINRThreshold`, `MURISQuadFeasible`, `MURISSDRFeasible`,
  `murISSDRFeasible_rank_eq_one`, `muRIS_sinr_iff_quadFeasible`, `muRIS_sdr_equiv_sinr`,
  `muRIS_sdr_witness_two_by_two`.

## Source correspondence

Corresponds to `p141_SPIM_IRS_v3_TWC_revision.tex`
(`arXiv:2603.12619v1`):
- Section V, Eq. (35)–(36) (L684–692), L706, and L1150–1152:
  `HasCombinerConstantModulus`, `integral_normSq_combiner_noise_eq`, `muReceivedSignal`,
  `muBasebandSignal`, `muBasebandSignal_eq_signal_add_iui_add_noise`, `muSINR`, `muGamma`.
- Section V, Lemma 3 (Eq. (37), L700–707) and Appendix C Eq. (58)–(67) (L1135–1190):
  `seSPIMMU`, `muAPMMI`, `muSpatialMIIntegrand`,
  `muSpatialMIIntegrand_eq_logb_div`, `muSpatialMI`, `muSpatialMI_eq_integral_sub`,
  `muSpatialMI_ge_lowerBound`, `muTotalMIBound_add_bias_eq_seSPIMMU`,
  `seSPIMMU_le_total_mi_sub_bias`, `seSPIMMU_one_eq`.
- Section V-A, Eq. (38)–(43) (L719–759):
  `muUplinkChannelBR`, `muUplinkChannelRU`, `muStackedChannelRU`, `muStackedPilotVec`,
  `muPilotBasisMatrix`, `muCollectedPilots`, `muStackedChannelRU_mulVec`,
  `muCollectedPilots_col_eq_sum`, `muDictionaryBS`, `muBlockSelectionMatrix`,
  `hasConstantModulus_muDictionaryBS_mul_blockSelection`, `muReceiverTopK_spec`.
- Section V-B, Eq. (44)–(46) (L764–791):
  `muRISVectorAsWritten`, `muRISVectorRepaired`, `dotProduct_muRISVectorRepaired`,
  `muRISQuadMatrix`, `muRIS_quadForm_eq_normSq`, `muRIS_trace_outer_eq_quadForm`,
  `MURSINRThreshold`, `MURISQuadFeasible`, `MURISSDRFeasible`, `murISSDRFeasible_rank_eq_one`,
  `muRIS_sinr_iff_quadFeasible`, `muRIS_sdr_equiv_sinr`, `muRIS_sdr_witness_two_by_two`.

## Formalization Notes

- **Multi-user RIS SDR (Section V-B, L772–790)**: the quadratic reformulation Eq. (45) and SDR
  equivalence Eq. (46) exhibit three statement discrepancies:
  (1) `z_{u₁,u₂,i}` at L772 uses `H_{RU, u₂}` instead of `H_{RU, u₁}`,
  (2) `diag{c_{u₁,i}ᴴ H_{RU}} H_{BR} A_i b_{u₂,i}` yields `ψᵀ z` rather than `ψᴴ z` (missing
  conjugation on `z`), and (3) placing `+ σ_n²` inside `∑_{u' ≠ u}` gives `(U - 1) σ_n²` instead
  of `U σ_n²`. Using `muRISVectorRepaired` and `(U : ℝ) * σSq` restores `muRIS_sdr_equiv_sinr`.
- **Unit symbol norm & SDR rank**: Section V-B (L772) drops the symbol scalars `s_{u'}` present in
  Lemma 3 (L706) under the Section II unit-symbol-power convention (`‖s u'‖ = 1` in
  `muRIS_sinr_iff_quadFeasible` and `muRIS_sdr_equiv_sinr`). In Eq. (46) (L788), `MURISSDRFeasible`
  states `Θ.rank ≤ 1` so the equivalence holds uniformly for all `M : ℕ`, coinciding with
  `Θ.rank = 1` for every `M ≥ 1` (`murISSDRFeasible_rank_eq_one`).
- **Multi-user receiver metric (L758)**: the inline formula writes `|c̃_{u,i,ℓ} y_{u,i}|` without
  the Hermitian transpose `ᴴ` shown in single-user Eq. (34) (L651); `muReceiverTopK_spec` uses
  `receiverStrength` (`star c ⬝ᵥ y`).
-/

public section

namespace Papers.arxiv_2603_12619

open MeasureTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder

/-! ### 1. Multi-user downlink signal model and SINR -/

section DownlinkModel

variable {NBar N N_RF : ℕ}

/-- Constant-modulus constraint for multi-user combiners `c : Fin U → Fin NBar → ℂ`. -/
@[expose]
def HasCombinerConstantModulus {U : ℕ} (c : Fin U → Fin NBar → ℂ) : Prop :=
  ∀ (u : Fin U) (n : Fin NBar), ‖c u n‖ = (Real.sqrt NBar)⁻¹

@[grind =]
theorem hasCombinerConstantModulus_iff {U : ℕ} (c : Fin U → Fin NBar → ℂ) :
    HasCombinerConstantModulus c ↔ ∀ (u : Fin U) (n : Fin NBar), ‖c u n‖ = (Real.sqrt NBar)⁻¹ :=
  Iff.rfl

/-- Under `HasCombinerConstantModulus c` with `0 < NBar`, `∑ n, normSq (c u n) = 1`. -/
theorem sum_normSq_eq_one_of_hasCombinerConstantModulus {U : ℕ} (hNBar : 0 < NBar)
    {c : Fin U → Fin NBar → ℂ} (hc : HasCombinerConstantModulus c) (u : Fin U) :
    ∑ n : Fin NBar, Complex.normSq (c u n) = 1 := by
  have hterm : ∀ n : Fin NBar, Complex.normSq (c u n) = (NBar : ℝ)⁻¹ := fun n ↦ by
    rw [Complex.normSq_eq_norm_sq, hc u n, inv_pow, Real.sq_sqrt (Nat.cast_nonneg NBar)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hNBar.ne')

/-- Under `n ~ CN(0, σ_n² I_{N̄})` (`0 ≤ σSq`, `0 < NBar`) and `HasCombinerConstantModulus c`,
the combined scalar noise `c_{u}ᴴ n` has second moment `E[|c_{u}ᴴ n|²] = σ_n²`. -/
theorem integral_normSq_combiner_noise_eq {U : ℕ} (hNBar : 0 < NBar) {σSq : ℝ}
    (hσ : 0 ≤ σSq) {c : Fin U → Fin NBar → ℂ} (hc : HasCombinerConstantModulus c)
    (u : Fin U) :
    (∫ n : Fin NBar → ℂ, Complex.normSq (star (c u) ⬝ᵥ n)
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin NBar → ℂ)
          ((σSq : ℂ) • (1 : Matrix (Fin NBar) (Fin NBar) ℂ)))) = σSq := by
  let A : Matrix (Fin 1) (Fin NBar) ℂ := Matrix.of fun _ m ↦ star (c u m)
  let B₁ : Matrix (Fin NBar) (Fin NBar) ℂ := 1
  let C : Matrix (Fin NBar) (Fin NBar) ℂ := (σSq : ℂ) • (1 : Matrix (Fin NBar) (Fin NBar) ℂ)
  let μ : Measure (Fin NBar → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 C
  have hsig : ∀ n : Fin NBar → ℂ, star (c u) ⬝ᵥ n = transmitSignal A B₁ n 0 := fun n ↦ by
    simp [transmitSignal_def, A, B₁, Matrix.mulVec, dotProduct]
  have hint_prod : ∀ (j₁ j₂ : Fin NBar),
      Integrable (fun n : Fin NBar → ℂ ↦ n j₁ * star (n j₂)) μ := fun j₁ j₂ ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 C j₁ j₂
  have hint_mul : Integrable (fun n : Fin NBar → ℂ ↦
      transmitSignal A B₁ n 0 * star (transmitSignal A B₁ n 0)) μ := by
    have hint_c : Integrable (fun n : Fin NBar → ℂ ↦
        ∑ j₁ : Fin NBar, ∑ j₂ : Fin NBar,
          (A 0 j₁ * star (A 0 j₂)) * (n j₁ * star (n j₂))) μ :=
      integrable_finsetSum _ fun j₁ _ ↦
        integrable_finsetSum _ fun j₂ _ ↦ (hint_prod j₁ j₂).const_mul _
    refine hint_c.congr (ae_of_all _ fun n ↦ ?_)
    simp only [transmitSignal_def, B₁, Matrix.mul_one, Matrix.mulVec, dotProduct, star_sum,
      star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
  have hEq : (fun n : Fin NBar → ℂ ↦ Complex.normSq (star (c u) ⬝ᵥ n)) =
      fun n : Fin NBar → ℂ ↦
        Complex.reCLM (transmitSignal A B₁ n 0 * star (transmitSignal A B₁ n 0)) := by
    ext n
    rw [hsig n]
    have h := congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := transmitSignal A B₁ n 0))
    simpa [mul_comm, Complex.reCLM_apply] using h
  rw [hEq, Complex.reCLM.integral_comp_comm hint_mul, Complex.reCLM_apply,
    integral_transmitSignal_mul_conj_properComplexGaussian A B₁ hσ 0 0]
  have hAA : ((A * B₁) * (A * B₁)ᴴ) 0 0 = ((∑ m : Fin NBar, Complex.normSq (c u m) : ℝ) : ℂ) := by
    simp only [B₁, Matrix.mul_one]
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [A, Matrix.of_apply, Matrix.conjTranspose_apply, star_star]
    simpa [RCLike.star_def] using (Complex.normSq_eq_conj_mul_self (z := c u m)).symm
  rw [Matrix.smul_apply, hAA, sum_normSq_eq_one_of_hasCombinerConstantModulus hNBar hc u,
    Complex.ofReal_one, smul_eq_mul, mul_one, Complex.ofReal_re]

/-- Downlink received signal vector `y_{u,i} = H_u A_i (∑ u', s_{u'} b_{u',i}) + n` at user `u`. -/
@[expose]
def muReceivedSignal {U : ℕ} (H : Fin U → Matrix (Fin NBar) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N_RF) ℂ) (b : Fin U → Fin N_RF → ℂ)
    (s : Fin U → ℂ) (n : Fin NBar → ℂ) (u : Fin U) : Fin NBar → ℂ :=
  (H u) *ᵥ (A *ᵥ ∑ u' : Fin U, s u' • b u') + n

/-- Combined scalar baseband signal `y_{u,i} = c_{u,i}ᴴ y_{u,i}` at user `u`. -/
@[expose]
def muBasebandSignal {U : ℕ} (c : Fin U → Fin NBar → ℂ)
    (H : Fin U → Matrix (Fin NBar) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin U → Fin N_RF → ℂ) (s : Fin U → ℂ) (n : Fin NBar → ℂ) (u : Fin U) : ℂ :=
  star (c u) ⬝ᵥ muReceivedSignal H A b s n u

/-- Decomposition of `muBasebandSignal` into desired signal, inter-user interference, and
combined noise. -/
theorem muBasebandSignal_eq_signal_add_iui_add_noise {U : ℕ} (c : Fin U → Fin NBar → ℂ)
    (H : Fin U → Matrix (Fin NBar) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin U → Fin N_RF → ℂ) (s : Fin U → ℂ) (n : Fin NBar → ℂ) (u : Fin U) :
    muBasebandSignal c H A b s n u =
      star (c u) ⬝ᵥ ((H u) *ᵥ (A *ᵥ (s u • b u))) +
        (∑ u' ∈ Finset.univ.erase u, star (c u) ⬝ᵥ ((H u) *ᵥ (A *ᵥ (s u' • b u')))) +
        star (c u) ⬝ᵥ n := by
  rw [muBasebandSignal, muReceivedSignal, dotProduct_add,
    Matrix.mulVec_sum, Matrix.mulVec_sum, dotProduct_sum]
  rw [← Finset.add_sum_erase Finset.univ
    (fun u' : Fin U ↦ star (c u) ⬝ᵥ ((H u) *ᵥ (A *ᵥ (s u' • b u')))) (Finset.mem_univ u)]

/-- Per-user signal-to-interference-plus-noise ratio (SINR) with `U` users and noise variance
`σSq`. -/
@[expose]
noncomputable def muSINR (U : ℕ) (σSq : ℝ) (c : Fin U → Fin NBar → ℂ)
    (H : Fin U → Matrix (Fin NBar) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin U → Fin N_RF → ℂ) (s : Fin U → ℂ) (u : Fin U) : ℝ :=
  ((U : ℝ)⁻¹ * Complex.normSq (star (c u) ⬝ᵥ ((H u) *ᵥ (A *ᵥ (s u • b u))))) /
    ((U : ℝ)⁻¹ * ∑ u' ∈ Finset.univ.erase u,
      Complex.normSq (star (c u) ⬝ᵥ ((H u) *ᵥ (A *ᵥ (s u' • b u')))) + σSq)

/-- Effective normalized variance parameter `γ_{u,i} = 1 + SINR_{u,i}`. -/
@[expose]
noncomputable def muGamma (U : ℕ) (σSq : ℝ) (c : Fin U → Fin NBar → ℂ)
    (H : Fin U → Matrix (Fin NBar) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin U → Fin N_RF → ℂ) (s : Fin U → ℂ) (u : Fin U) : ℝ :=
  1 + muSINR U σSq c H A b s u

/-- Nonnegativity of `muSINR` for any nonnegative noise variance `0 ≤ σSq`. -/
theorem muSINR_nonneg (U : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) (c : Fin U → Fin NBar → ℂ)
    (H : Fin U → Matrix (Fin NBar) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin U → Fin N_RF → ℂ) (s : Fin U → ℂ) (u : Fin U) :
    0 ≤ muSINR U σSq c H A b s u := by
  rw [muSINR]
  exact div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg U)) (Complex.normSq_nonneg _))
    (add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg U))
      (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)) hσ)

/-- Lower bound `1 ≤ muGamma` for any nonnegative noise variance `0 ≤ σSq`. -/
theorem one_le_muGamma (U : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) (c : Fin U → Fin NBar → ℂ)
    (H : Fin U → Matrix (Fin NBar) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin U → Fin N_RF → ℂ) (s : Fin U → ℂ) (u : Fin U) :
    1 ≤ muGamma U σSq c H A b s u := by
  rw [muGamma]; linarith [muSINR_nonneg U hσ c H A b s u]

/-- Strict positivity `0 < muGamma` for any nonnegative noise variance `0 ≤ σSq`. -/
theorem muGamma_pos (U : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) (c : Fin U → Fin NBar → ℂ)
    (H : Fin U → Matrix (Fin NBar) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin U → Fin N_RF → ℂ) (s : Fin U → ℂ) (u : Fin U) :
    0 < muGamma U σSq c H A b s u :=
  lt_of_lt_of_le one_pos (one_le_muGamma U hσ c H A b s u)

end DownlinkModel

/-! ### 2. Multi-user spectral efficiency and Gaussian-mixture bounds -/

/-- Closed-form multi-user SPIM spectral efficiency summed across `U` users. -/
@[expose]
noncomputable def seSPIMMU (U S : ℕ) (gamma : Fin U → Fin S → ℝ) : ℝ :=
  ∑ u : Fin U, (Real.logb 2 (S / 2 : ℝ) -
    (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, (gamma u i + gamma u j)⁻¹))

/-- Per-user conventional APM mutual information `S⁻¹ ∑ i, log₂(γ_{u,i})`. -/
@[expose]
noncomputable def muAPMMI {U S : ℕ} (gamma : Fin U → Fin S → ℝ) (u : Fin U) : ℝ :=
  (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (gamma u i)

/-- Pointwise integrand for the per-user Gaussian-mixture spatial mutual information. -/
@[expose]
noncomputable def muSpatialMIIntegrand {U S : ℕ} (gamma : Fin U → Fin S → ℝ)
    (u : Fin U) (i : Fin S) (y : ℂ) : ℝ :=
  InformationTheory.complexGaussianPDF (gamma u i) y *
      Real.logb 2 (InformationTheory.complexGaussianPDF (gamma u i) y) -
    InformationTheory.complexGaussianPDF (gamma u i) y *
      Real.logb 2 ((S : ℝ)⁻¹ * ∑ j : Fin S, InformationTheory.complexGaussianPDF (gamma u j) y)

/-- Pointwise log-ratio identity `muSpatialMIIntegrand = f(y|i) log₂(f(y|i) / (S⁻¹ ∑_j f(y|j)))`
for positive variances `0 < gamma u i`. -/
theorem muSpatialMIIntegrand_eq_logb_div {U S : ℕ} (hS : 0 < S)
    {gamma : Fin U → Fin S → ℝ} (hgamma : ∀ u i, 0 < gamma u i) (u : Fin U) (i : Fin S)
    (y : ℂ) :
    muSpatialMIIntegrand gamma u i y =
      InformationTheory.complexGaussianPDF (gamma u i) y * Real.logb 2
        (InformationTheory.complexGaussianPDF (gamma u i) y /
          ((S : ℝ)⁻¹ * ∑ j : Fin S, InformationTheory.complexGaussianPDF (gamma u j) y)) := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hfi := InformationTheory.complexGaussianPDF_ne_zero (hgamma u i) y
  have hmix :
      (S : ℝ)⁻¹ * ∑ j : Fin S, InformationTheory.complexGaussianPDF (gamma u j) y ≠ 0 :=
    (mul_pos (inv_pos.mpr hS_pos) (Finset.sum_pos
      (fun j _ ↦ InformationTheory.complexGaussianPDF_pos (hgamma u j) y)
      ⟨i, Finset.mem_univ i⟩)).ne'
  rw [muSpatialMIIntegrand, Real.logb_div hfi hmix]
  ring

/-- Per-user spatial-index mutual information defined as an integral of circularly symmetric
complex Gaussian mixture densities over `ℂ`. -/
@[expose]
noncomputable def muSpatialMI {U S : ℕ} (gamma : Fin U → Fin S → ℝ) (u : Fin U) : ℝ :=
  (S : ℝ)⁻¹ * ∑ i : Fin S,
    ((∫ y : ℂ, InformationTheory.complexGaussianPDF (gamma u i) y *
        Real.logb 2 (InformationTheory.complexGaussianPDF (gamma u i) y)) -
      ∫ y : ℂ, InformationTheory.complexGaussianPDF (gamma u i) y *
        Real.logb 2 ((S : ℝ)⁻¹ * ∑ j : Fin S, InformationTheory.complexGaussianPDF (gamma u j) y))

/-- Single-integral representation of `muSpatialMI` over `muSpatialMIIntegrand`. -/
theorem muSpatialMI_eq_integral_sub {U S : ℕ} (hS : 0 < S)
    {gamma : Fin U → Fin S → ℝ} (hgamma : ∀ u i, 0 < gamma u i) (u : Fin U) :
    muSpatialMI gamma u = (S : ℝ)⁻¹ * ∑ i : Fin S, ∫ y : ℂ, muSpatialMIIntegrand gamma u i y := by
  rw [muSpatialMI]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (integral_sub
    (InformationTheory.integrable_complexGaussianPDF_mul_logb_two (hgamma u i))
    (InformationTheory.integrable_complexGaussianPDF_mul_logb_mixture hS (hgamma u) i)).symm

/-- Jensen concavity lower bound on the per-user Gaussian-mixture spatial mutual information. -/
theorem muSpatialMI_ge_lowerBound {U S : ℕ} (hS : 0 < S)
    {gamma : Fin U → Fin S → ℝ} (hgamma : ∀ u i, 0 < gamma u i) (u : Fin U) :
    muSpatialMI gamma u ≥ Real.logb 2 (S / Real.exp 1) -
      (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, gamma u i / (gamma u i + gamma u j)) :=
  InformationTheory.complexGaussianMixtureMILowerBound hS (hgamma u)

/-- Exact bias-compensated identity equating `seSPIMMU U S gamma` to the user sum of APM mutual
information plus the Gaussian-mixture lower bound minus `1 - log₂ e`. -/
theorem muTotalMIBound_add_bias_eq_seSPIMMU (U S : ℕ) (hS : 0 < S)
    {gamma : Fin U → Fin S → ℝ} (hgamma : ∀ u i, 0 < gamma u i) :
    (∑ u : Fin U,
      ((S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (gamma u i) +
        (Real.logb 2 (S / Real.exp 1) -
          (S : ℝ)⁻¹ * ∑ i : Fin S,
            Real.logb 2 (∑ j : Fin S, gamma u i / (gamma u i + gamma u j))) -
        (1 - Real.logb 2 (Real.exp 1)))) = seSPIMMU U S gamma := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [seSPIMMU]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsplit :
      ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, gamma u i / (gamma u i + gamma u j)) =
        ∑ i : Fin S, Real.logb 2 (gamma u i) +
          ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, (gamma u i + gamma u j)⁻¹) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_pos : 0 < ∑ j : Fin S, (gamma u i + gamma u j)⁻¹ :=
      Finset.sum_pos (fun j _ ↦ inv_pos.mpr (add_pos (hgamma u i) (hgamma u j)))
        ⟨i, Finset.mem_univ i⟩
    have hfac : ∑ j : Fin S, gamma u i / (gamma u i + gamma u j) =
        gamma u i * ∑ j : Fin S, (gamma u i + gamma u j)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ div_eq_mul_inv _ _
    rw [hfac, Real.logb_mul (hgamma u i).ne' hsum_pos.ne']
  have hlog_e : Real.logb 2 ((S : ℝ) / Real.exp 1) = Real.logb 2 S - Real.logb 2 (Real.exp 1) :=
    Real.logb_div hS_pos.ne' (Real.exp_pos 1).ne'
  have hlog_two : Real.logb 2 ((S : ℝ) / 2) = Real.logb 2 S - 1 := by
    rw [Real.logb_div hS_pos.ne' two_ne_zero, Real.logb_self_eq_one one_lt_two]
  rw [hsplit, mul_add, hlog_e, hlog_two]
  ring

/-- Upper bound showing `seSPIMMU U S gamma` never exceeds the sum over users of APM and spatial
mutual informations minus the per-user asymptotic bias `1 - log₂ e`. -/
theorem seSPIMMU_le_total_mi_sub_bias (U S : ℕ) (hS : 0 < S)
    {gamma : Fin U → Fin S → ℝ} (hgamma : ∀ u i, 0 < gamma u i) :
    seSPIMMU U S gamma ≤
      ∑ u : Fin U, (muAPMMI gamma u + muSpatialMI gamma u - (1 - Real.logb 2 (Real.exp 1))) := by
  rw [← muTotalMIBound_add_bias_eq_seSPIMMU U S hS hgamma]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hlb := muSpatialMI_ge_lowerBound hS hgamma u
  rw [muAPMMI]
  linarith

/-- Reduction of `seSPIMMU` at `S = 1` to conventional multi-user sum rate
`∑ u, log₂(γ_{u,0})`. -/
theorem seSPIMMU_one_eq (U : ℕ) {gamma : Fin U → Fin 1 → ℝ} (hgamma : ∀ u, 0 < gamma u 0) :
    seSPIMMU U 1 gamma = ∑ u : Fin U, Real.logb 2 (gamma u 0) := by
  rw [seSPIMMU]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
  rw [Real.logb_div one_ne_zero two_ne_zero, Real.logb_one, zero_sub,
    Real.logb_self_eq_one one_lt_two, Real.logb_inv, ← two_mul,
    Real.logb_mul two_ne_zero (hgamma u).ne', Real.logb_self_eq_one one_lt_two]
  ring

/-! ### 3. Multi-user uplink channels, collected pilots, and beamformers -/

/-- Multi-user Saleh–Valenzuela uplink BS–RIS channel `G̃_BR ∈ ℂ^{N × (My*Mz)}` over `U * L`
multipath components. -/
@[expose]
noncomputable def muUplinkChannelBR (N My Mz : ℕ) {L U : ℕ} (d lam : ℝ)
    (α : Fin L → Fin U → ℂ) (ϑr θt φt : Fin L → Fin U → ℝ) :
    Matrix (Fin N) (Fin (My * Mz)) ℂ :=
  ((Real.sqrt (((N * (My * Mz) : ℕ) : ℝ) / ((U * L : ℕ) : ℝ)) : ℝ) : ℂ) •
    ∑ l : Fin L, ∑ u : Fin U, α l u • Matrix.vecMulVec
      (ulaSteeringVector N d lam (ϑr l u)) (star (upaSteeringVector My Mz d lam (θt l u) (φt l u)))

/-- Multi-user Saleh–Valenzuela uplink RIS–user channel `G̃_{RU_u} ∈ ℂ^{(My*Mz) × N̄}` for
user `u`. -/
@[expose]
noncomputable def muUplinkChannelRU (My Mz NBar : ℕ) {L U : ℕ} (d lam : ℝ)
    (β : Fin L → Fin U → ℂ) (θr φr ϑt : Fin L → Fin U → ℝ) (u : Fin U) :
    Matrix (Fin (My * Mz)) (Fin NBar) ℂ :=
  ((Real.sqrt ((((My * Mz) * NBar : ℕ) : ℝ) / (L : ℝ)) : ℝ) : ℂ) •
    ∑ l : Fin L, β l u • Matrix.vecMulVec
      (upaSteeringVector My Mz d lam (θr l u) (φr l u))
      (star (ulaSteeringVector NBar d lam (ϑt l u)))

/-- Stacked multi-user RIS–user uplink channel `Ḡ_RU = [G̃_{RU,1}, ..., G̃_{RU,U}]`. -/
@[expose]
def muStackedChannelRU {M NBar U : ℕ}
    (G_RU : Fin U → Matrix (Fin M) (Fin NBar) ℂ) : Matrix (Fin M) (Fin (U * NBar)) ℂ :=
  Matrix.of fun m j ↦ let p := finProdFinEquiv.symm j; G_RU p.1 m p.2

/-- Stacked multi-user uplink pilot vector `s̄_t = [s̃_{t,1}ᵀ, ..., s̃_{t,U}ᵀ]ᵀ`. -/
@[expose]
def muStackedPilotVec {NBar U : ℕ} (s : Fin U → Fin NBar → ℂ) : Fin (U * NBar) → ℂ :=
  fun j ↦ let p := finProdFinEquiv.symm j; s p.1 p.2

/-- Effective uplink RIS-modulated pilot matrix `X̄ = [Ψ_1 Ḡ_RU s̄_1, ..., Ψ_T Ḡ_RU s̄_T]`. -/
@[expose]
def muPilotBasisMatrix {M NBar U T : ℕ} (Ψ : Fin T → Matrix (Fin M) (Fin M) ℂ)
    (G_RU : Fin U → Matrix (Fin M) (Fin NBar) ℂ) (s : Fin T → Fin U → Fin NBar → ℂ) :
    Matrix (Fin M) (Fin T) ℂ :=
  Matrix.of fun m t ↦ ((Ψ t) *ᵥ (muStackedChannelRU G_RU *ᵥ muStackedPilotVec (s t))) m

/-- Compact multi-user collected pilot matrix `R̄ = G̃_BR X̄ + N̄`. -/
@[expose]
def muCollectedPilots {N M T : ℕ} (G_BR : Matrix (Fin N) (Fin M) ℂ)
    (X_bar : Matrix (Fin M) (Fin T) ℂ) (N_bar : Matrix (Fin N) (Fin T) ℂ) :
    Matrix (Fin N) (Fin T) ℂ :=
  G_BR * X_bar + N_bar

/-- Block product identity `Ḡ_RU s̄ = ∑ u, G̃_{RU,u} s̃_u`. -/
theorem muStackedChannelRU_mulVec {M NBar U : ℕ}
    (G_RU : Fin U → Matrix (Fin M) (Fin NBar) ℂ) (s : Fin U → Fin NBar → ℂ) :
    muStackedChannelRU G_RU *ᵥ muStackedPilotVec s = ∑ u : Fin U, (G_RU u) *ᵥ (s u) := by
  ext m
  simp only [Matrix.mulVec, dotProduct, muStackedChannelRU, muStackedPilotVec, Matrix.of_apply,
    Finset.sum_apply]
  refine (Fintype.sum_equiv (finProdFinEquiv.symm : Fin (U * NBar) ≃ Fin U × Fin NBar)
    (fun j ↦ G_RU (finProdFinEquiv.symm j).1 m (finProdFinEquiv.symm j).2 *
      s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
    (fun p : Fin U × Fin NBar ↦ G_RU p.1 m p.2 * s p.1 p.2) fun _ ↦ rfl).trans ?_
  exact Fintype.sum_prod_type _

/-- Columnwise equivalence between `muCollectedPilots` and the sum of per-user received pilots
`∑ u, (G̃_BR Ψ_t G̃_{RU,u} s̃_{t,u} + n_{t,u})`. -/
theorem muCollectedPilots_col_eq_sum {N M NBar U T : ℕ}
    (G_BR : Matrix (Fin N) (Fin M) ℂ) (Ψ : Fin T → Matrix (Fin M) (Fin M) ℂ)
    (G_RU : Fin U → Matrix (Fin M) (Fin NBar) ℂ) (s : Fin T → Fin U → Fin NBar → ℂ)
    (nNoise : Fin T → Fin U → Fin N → ℂ) (t : Fin T) (n : Fin N) :
    muCollectedPilots G_BR (muPilotBasisMatrix Ψ G_RU s)
        (Matrix.of fun k j ↦ (∑ u : Fin U, nNoise j u) k) n t =
      (∑ u : Fin U, (G_BR *ᵥ ((Ψ t) *ᵥ ((G_RU u) *ᵥ (s t u))) + nNoise t u)) n := by
  rw [muCollectedPilots, Matrix.add_apply, Matrix.of_apply]
  have hmul : (G_BR * muPilotBasisMatrix Ψ G_RU s) n t =
      (G_BR *ᵥ ((Ψ t) *ᵥ (∑ u : Fin U, (G_RU u) *ᵥ (s t u)))) n := by
    rw [← muStackedChannelRU_mulVec]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, muPilotBasisMatrix, Matrix.of_apply]
  rw [hmul, Matrix.mulVec_sum, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Pi.add_apply, Finset.sum_add_distrib]

/-- Multi-user BS analog steering dictionary `Ã_C = [a_BS(ϑ̂_{1,1}), ..., a_BS(ϑ̂_{L,U})]`. -/
@[expose]
noncomputable def muDictionaryBS (N : ℕ) {L U : ℕ} (d lam : ℝ) (ϑ_hat : Fin L → Fin U → ℝ) :
    Matrix (Fin N) (Fin (U * L)) ℂ :=
  Matrix.of fun n k ↦ let p := finProdFinEquiv.symm k; ulaSteeringVector N d lam (ϑ_hat p.2 p.1) n

/-- Block-diagonal multi-user path selection matrix `Ẽ_i = blkdiag(E_{1,i}, ..., E_{U,i})`. -/
@[expose]
def muBlockSelectionMatrix {U L L_S : ℕ} (E : Fin U → Matrix (Fin L) (Fin L_S) ℂ) :
    Matrix (Fin (U * L)) (Fin (U * L_S)) ℂ :=
  Matrix.of fun row col ↦
    let r := finProdFinEquiv.symm row
    let c := finProdFinEquiv.symm col
    if r.1 = c.1 then E r.1 r.2 c.2 else 0

/-- Selecting `L_S` paths per user from `muDictionaryBS` via `muBlockSelectionMatrix` and
`selectionMatrix` preserves `HasConstantModulus` (`|A_{n,r}| = (√N)⁻¹`). -/
theorem hasConstantModulus_muDictionaryBS_mul_blockSelection {N U L L_S : ℕ} (d lam : ℝ)
    (ϑ_hat : Fin L → Fin U → ℝ) (idx : Fin U → Fin L_S → Fin L) :
    HasConstantModulus
      (muDictionaryBS N d lam ϑ_hat *
        muBlockSelectionMatrix (fun u ↦ selectionMatrix (idx u))) := by
  intro n col
  set c := finProdFinEquiv.symm col
  have hentry :
      (muDictionaryBS N d lam ϑ_hat *
          muBlockSelectionMatrix (fun u ↦ selectionMatrix (idx u))) n col =
        ulaSteeringVector N d lam (ϑ_hat (idx c.1 c.2) c.1) n := by
    rw [Matrix.mul_apply]
    have heq :
        (∑ row : Fin (U * L), muDictionaryBS N d lam ϑ_hat n row *
            muBlockSelectionMatrix (fun u ↦ selectionMatrix (idx u)) row col) =
          ∑ p : Fin U × Fin L, ulaSteeringVector N d lam (ϑ_hat p.2 p.1) n *
            (if p.1 = c.1 then (if p.2 = idx p.1 c.2 then (1 : ℂ) else 0) else 0) :=
      Fintype.sum_equiv (finProdFinEquiv.symm : Fin (U * L) ≃ Fin U × Fin L) _ _ fun row ↦ by
        simp only [muDictionaryBS, muBlockSelectionMatrix, selectionMatrix_apply,
          Matrix.of_apply, c]
    rw [heq, Fintype.sum_prod_type]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single c.1
      (fun u _ hu ↦ by simp [hu]) (fun h ↦ absurd (Finset.mem_univ c.1) h)]
    simp
  rw [hentry]
  exact norm_ulaSteeringVector_apply N d lam (ϑ_hat (idx c.1 c.2) c.1) n

/-- Multi-user path recovery at user `u`: sorting `ℓ ↦ receiverStrength (c_tilde u i ℓ) y` via
`spimTopKIndices L_S` recovers `L_S` indices (`L_S ≤ L`) dominating all unselected paths. -/
theorem muReceiverTopK_spec {U S L L_S NBar : ℕ} (hLS : L_S ≤ L)
    (c_tilde : Fin U → Fin S → Fin L → Fin NBar → ℂ) (y : Fin U → Fin S → Fin NBar → ℂ)
    (u : Fin U) (i : Fin S) :
    let recIdx := spimTopKIndices L_S (fun ℓ ↦ receiverStrength (c_tilde u i ℓ) (y u i))
    recIdx.card = L_S ∧
      ∀ a ∈ recIdx, ∀ b ∉ recIdx,
        receiverStrength (c_tilde u i b) (y u i) ≤ receiverStrength (c_tilde u i a) (y u i) :=
  ⟨spimTopKIndices_card hLS _, fun _ ha _ hb ↦ spimTopKIndices_spec _ ha hb⟩

/-! ### 4. Multi-user RIS phase design and SDR rank-one equivalence -/

section MultiUserRIS

variable {NBar M N N_RF : ℕ}

/-- Unconjugated cross-indexed effective channel vector
`z_{u₁,u₂,i} = diag{c_{u₁,i}ᴴ H_{RU,u₂}} H_{BR} A_i b_{u₂,i}`. -/
@[expose]
def muRISVectorAsWritten (c : Fin NBar → ℂ) (H_RU_other : Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin N_RF → ℂ) : Fin M → ℂ :=
  fun m ↦ (H_RU_otherᵀ *ᵥ star c) m * (H_BR *ᵥ (A *ᵥ b)) m

/-- Entrywise evaluation of `muRISVectorAsWritten`. -/
@[simp, grind =]
theorem muRISVectorAsWritten_apply (c : Fin NBar → ℂ) (H_RU_other : Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin N_RF → ℂ) (m : Fin M) :
    muRISVectorAsWritten c H_RU_other H_BR A b m =
      (H_RU_otherᵀ *ᵥ star c) m * (H_BR *ᵥ (A *ᵥ b)) m :=
  rfl

/-- Effective RIS channel vector
`z_{u₁,u₂,i} = star (diag{c_{u₁,i}ᴴ H_{RU,u₁}} H_{BR} A_i b_{u₂,i})` aligned so `ψᴴ z` matches
the conjugate of the cascaded inner product. -/
@[expose]
def muRISVectorRepaired (c : Fin NBar → ℂ) (H_RU : Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin N_RF → ℂ) : Fin M → ℂ :=
  fun m ↦ (H_RUᴴ *ᵥ c) m * star ((H_BR *ᵥ (A *ᵥ b)) m)

/-- Entrywise evaluation of `muRISVectorRepaired`. -/
@[simp, grind =]
theorem muRISVectorRepaired_apply (c : Fin NBar → ℂ) (H_RU : Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin N_RF → ℂ) (m : Fin M) :
    muRISVectorRepaired c H_RU H_BR A b m =
      (H_RUᴴ *ᵥ c) m * star ((H_BR *ᵥ (A *ᵥ b)) m) :=
  rfl

/-- Characterization of `muRISVectorRepaired` as entrywise conjugate of
`diag{cᴴ H_{RU}} H_{BR} A b`. -/
theorem muRISVectorRepaired_eq_star (c : Fin NBar → ℂ) (H_RU : Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin N_RF → ℂ) :
    muRISVectorRepaired c H_RU H_BR A b =
      star (fun m ↦ (H_RUᵀ *ᵥ star c) m * (H_BR *ᵥ (A *ᵥ b)) m) := by
  ext m
  rw [muRISVectorRepaired_apply, Pi.star_apply, star_mul']
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    star_sum, star_mul', Pi.star_apply, star_star]

/-- Inner-product alignment `star v ⬝ᵥ z = star (star c ⬝ᵥ (H_RU * diag(v) * H_BR) *ᵥ (A *ᵥ b))`
for `muRISVectorRepaired`. -/
theorem dotProduct_muRISVectorRepaired (v : Fin M → ℂ) (c : Fin NBar → ℂ)
    (H_RU : Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N_RF) ℂ) (b : Fin N_RF → ℂ) :
    star v ⬝ᵥ muRISVectorRepaired c H_RU H_BR A b =
      star (star c ⬝ᵥ (cascadedChannel H_RU (risPhaseMatrixComplex v) H_BR *ᵥ (A *ᵥ b))) := by
  rw [cascadedChannel_def, risPhaseMatrixComplex_def, muRISVectorRepaired_eq_star]
  simp only [dotProduct, Pi.star_apply, ← star_mul', ← star_sum]
  congr 1
  let w : Fin M → ℂ := H_BR *ᵥ (A *ᵥ b)
  have hmul : (H_RU * Matrix.diagonal v * H_BR) *ᵥ (A *ᵥ b) =
      (H_RU * Matrix.diagonal v) *ᵥ w := by
    dsimp [w]; rw [← Matrix.mulVec_mulVec]
  rw [hmul]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.transpose_apply,
    Pi.star_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm
    (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset (Fin NBar)))]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [w]
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Squared-modulus identity `‖star v ⬝ᵥ z‖² = ‖cᴴ H_u A b‖²` for `muRISVectorRepaired`. -/
theorem normSq_dotProduct_muRISVectorRepaired (v : Fin M → ℂ) (c : Fin NBar → ℂ)
    (H_RU : Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N_RF) ℂ) (b : Fin N_RF → ℂ) :
    Complex.normSq (star v ⬝ᵥ muRISVectorRepaired c H_RU H_BR A b) =
      Complex.normSq
        (star c ⬝ᵥ (cascadedChannel H_RU (risPhaseMatrixComplex v) H_BR *ᵥ (A *ᵥ b))) := by
  rw [dotProduct_muRISVectorRepaired, RCLike.star_def, Complex.normSq_conj]

/-- Rank-one Hermitian quadratic matrix `Z = z zᴴ`. -/
@[expose]
def muRISQuadMatrix (z : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.vecMulVec z (star z)

/-- Definitional expansion of `muRISQuadMatrix`. -/
theorem muRISQuadMatrix_def (z : Fin M → ℂ) :
    muRISQuadMatrix z = Matrix.vecMulVec z (star z) :=
  rfl

/-- `muRISQuadMatrix z` is Hermitian for every `z : Fin M → ℂ`. -/
theorem isHermitian_muRISQuadMatrix (z : Fin M → ℂ) : (muRISQuadMatrix z).IsHermitian := by
  ext i j; simp [muRISQuadMatrix, Matrix.vecMulVec_apply, mul_comm]

/-- `muRISQuadMatrix z` is positive semidefinite for every `z : Fin M → ℂ`. -/
theorem posSemidef_muRISQuadMatrix (z : Fin M → ℂ) : (muRISQuadMatrix z).PosSemidef := by
  simpa only [muRISQuadMatrix, star_star] using Matrix.posSemidef_vecMulVec_star_self (star z)

private lemma re_quadForm_muRISQuadMatrix (z v : Fin M → ℂ) :
    (star v ⬝ᵥ muRISQuadMatrix z *ᵥ v).re = Complex.normSq (star v ⬝ᵥ z) := by
  have h : star v ⬝ᵥ muRISQuadMatrix z *ᵥ v = (star v ⬝ᵥ z) * star (star v ⬝ᵥ z) := by
    simp only [muRISQuadMatrix, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
      Pi.star_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Quadratic-form identity `(vᴴ Z_{u₁,u₂,i} v).re = |c_{u₁,i}ᴴ H_{u₁} A_i b_{u₂,i}|²`. -/
theorem muRIS_quadForm_eq_normSq (v : Fin M → ℂ) (c : Fin NBar → ℂ)
    (H_RU : Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N_RF) ℂ) (b : Fin N_RF → ℂ) :
    (star v ⬝ᵥ muRISQuadMatrix (muRISVectorRepaired c H_RU H_BR A b) *ᵥ v).re =
      Complex.normSq
        (star c ⬝ᵥ (cascadedChannel H_RU (risPhaseMatrixComplex v) H_BR *ᵥ (A *ᵥ b))) := by
  rw [re_quadForm_muRISQuadMatrix, normSq_dotProduct_muRISVectorRepaired]

/-- Trace-outer-product identity `Re(Tr(Z (v vᴴ))) = Re(vᴴ Z v)`. -/
theorem muRIS_trace_outer_eq_quadForm (Z : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ) :
    (Z * Matrix.vecMulVec v (star v)).trace.re = (star v ⬝ᵥ Z *ᵥ v).re := by
  have h : (Z * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ Z *ᵥ v := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h]

/-- Multi-user SINR threshold feasibility predicate across users `u` and spatial patterns `i`. -/
@[expose]
def MURSINRThreshold (U S : ℕ) (σSq : ℝ) (c : Fin S → Fin U → Fin NBar → ℂ)
    (H_RU : Fin U → Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ) (b : Fin S → Fin U → Fin N_RF → ℂ)
    (s : Fin U → ℂ) (κ : Fin U → ℝ) (v : Fin M → ℂ) : Prop :=
  ∀ (i : Fin S) (u : Fin U), κ u ≤ muSINR U σSq (c i)
    (fun u' ↦ cascadedChannel (H_RU u') (risPhaseMatrixComplex v) H_BR) (A i) (b i) s u

@[grind =]
theorem murSINRThreshold_iff (U S : ℕ) (σSq : ℝ) (c : Fin S → Fin U → Fin NBar → ℂ)
    (H_RU : Fin U → Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ) (b : Fin S → Fin U → Fin N_RF → ℂ)
    (s : Fin U → ℂ) (κ : Fin U → ℝ) (v : Fin M → ℂ) :
    MURSINRThreshold U S σSq c H_RU H_BR A b s κ v ↔
      ∀ (i : Fin S) (u : Fin U), κ u ≤ muSINR U σSq (c i)
        (fun u' ↦ cascadedChannel (H_RU u') (risPhaseMatrixComplex v) H_BR) (A i) (b i) s u :=
  Iff.rfl

/-- Quadratic RIS feasibility predicate using `muRISVectorRepaired` and scaled noise term
`(U : ℝ) * σSq`. -/
@[expose]
def MURISQuadFeasible (U S : ℕ) (σSq : ℝ) (c : Fin S → Fin U → Fin NBar → ℂ)
    (H_RU : Fin U → Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ) (b : Fin S → Fin U → Fin N_RF → ℂ)
    (κ : Fin U → ℝ) (v : Fin M → ℂ) : Prop :=
  ∀ (i : Fin S) (u : Fin U),
    let Z : Fin U → Matrix (Fin M) (Fin M) ℂ := fun u' ↦
      muRISQuadMatrix (muRISVectorRepaired (c i u) (H_RU u) H_BR (A i) (b i u'))
    κ u * (∑ u' ∈ Finset.univ.erase u, (star v ⬝ᵥ Z u' *ᵥ v).re + (U : ℝ) * σSq) ≤
      (star v ⬝ᵥ Z u *ᵥ v).re

@[grind =]
theorem muRISQuadFeasible_iff (U S : ℕ) (σSq : ℝ) (c : Fin S → Fin U → Fin NBar → ℂ)
    (H_RU : Fin U → Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ) (b : Fin S → Fin U → Fin N_RF → ℂ)
    (κ : Fin U → ℝ) (v : Fin M → ℂ) :
    MURISQuadFeasible U S σSq c H_RU H_BR A b κ v ↔
      ∀ (i : Fin S) (u : Fin U),
        let Z : Fin U → Matrix (Fin M) (Fin M) ℂ := fun u' ↦
          muRISQuadMatrix (muRISVectorRepaired (c i u) (H_RU u) H_BR (A i) (b i u'))
        κ u * (∑ u' ∈ Finset.univ.erase u, (star v ⬝ᵥ Z u' *ᵥ v).re + (U : ℝ) * σSq) ≤
          (star v ⬝ᵥ Z u *ᵥ v).re :=
  Iff.rfl

/-- Rank-one semidefinite relaxation (SDR) feasibility predicate on positive semidefinite matrices
`Θ` with `Θ.rank ≤ 1`, unit diagonal, and `(U : ℝ) * σSq` noise term. -/
@[expose]
def MURISSDRFeasible (U S : ℕ) (σSq : ℝ) (c : Fin S → Fin U → Fin NBar → ℂ)
    (H_RU : Fin U → Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ) (b : Fin S → Fin U → Fin N_RF → ℂ)
    (κ : Fin U → ℝ) (Θ : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  Θ.PosSemidef ∧ Θ.rank ≤ 1 ∧ (∀ m : Fin M, Θ m m = 1) ∧
    ∀ (i : Fin S) (u : Fin U),
      let Z : Fin U → Matrix (Fin M) (Fin M) ℂ := fun u' ↦
        muRISQuadMatrix (muRISVectorRepaired (c i u) (H_RU u) H_BR (A i) (b i u'))
      κ u * (∑ u' ∈ Finset.univ.erase u, (Z u' * Θ).trace.re + (U : ℝ) * σSq) ≤
        (Z u * Θ).trace.re

@[grind =]
theorem muRISSDRFeasible_iff (U S : ℕ) (σSq : ℝ) (c : Fin S → Fin U → Fin NBar → ℂ)
    (H_RU : Fin U → Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ) (b : Fin S → Fin U → Fin N_RF → ℂ)
    (κ : Fin U → ℝ) (Θ : Matrix (Fin M) (Fin M) ℂ) :
    MURISSDRFeasible U S σSq c H_RU H_BR A b κ Θ ↔
      Θ.PosSemidef ∧ Θ.rank ≤ 1 ∧ (∀ m : Fin M, Θ m m = 1) ∧
        ∀ (i : Fin S) (u : Fin U),
          let Z : Fin U → Matrix (Fin M) (Fin M) ℂ := fun u' ↦
            muRISQuadMatrix (muRISVectorRepaired (c i u) (H_RU u) H_BR (A i) (b i u'))
          κ u * (∑ u' ∈ Finset.univ.erase u, (Z u' * Θ).trace.re + (U : ℝ) * σSq) ≤
            (Z u * Θ).trace.re :=
  Iff.rfl

/-- Whenever `0 < M`, unit-diagonal SDR feasibility implies exact rank `Θ.rank = 1`. -/
theorem murISSDRFeasible_rank_eq_one (hM : 0 < M) {U S : ℕ} {σSq : ℝ}
    {c : Fin S → Fin U → Fin NBar → ℂ} {H_RU : Fin U → Matrix (Fin NBar) (Fin M) ℂ}
    {H_BR : Matrix (Fin M) (Fin N) ℂ} {A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ}
    {b : Fin S → Fin U → Fin N_RF → ℂ} {κ : Fin U → ℝ} {Θ : Matrix (Fin M) (Fin M) ℂ}
    (h : MURISSDRFeasible U S σSq c H_RU H_BR A b κ Θ) : Θ.rank = 1 := by
  let m₀ : Fin M := ⟨0, hM⟩
  let v₀ : Fin M → ℂ := Θ.col m₀
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h1 : v₀ m₀ = 0 := congrFun h0 m₀
    have h2 : v₀ m₀ = 1 := h.2.2.1 m₀
    exact zero_ne_one (h1.symm.trans h2)
  have hv₀_mem : v₀ ∈ LinearMap.range Θ.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self m₀)
  have h1_le : 1 ≤ Θ.rank := by
    calc 1 = Module.finrank ℂ (Submodule.span ℂ {v₀}) := (finrank_span_singleton hv₀_ne).symm
      _ ≤ Module.finrank ℂ (LinearMap.range Θ.mulVecLin) :=
            Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_mem))
      _ = Θ.rank := rfl
  exact le_antisymm h.2.1 h1_le

private lemma normSq_smul_eq_quadForm (v : Fin M → ℂ) (c : Fin NBar → ℂ)
    (H_RU : Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N_RF) ℂ) (b : Fin N_RF → ℂ) {s : ℂ} (hs : ‖s‖ = 1) :
    Complex.normSq
        (star c ⬝ᵥ (cascadedChannel H_RU (risPhaseMatrixComplex v) H_BR *ᵥ (A *ᵥ (s • b)))) =
      (star v ⬝ᵥ muRISQuadMatrix (muRISVectorRepaired c H_RU H_BR A b) *ᵥ v).re := by
  have hsmul : star c ⬝ᵥ (cascadedChannel H_RU (risPhaseMatrixComplex v) H_BR *ᵥ
        (A *ᵥ (s • b))) = s * (star c ⬝ᵥ (cascadedChannel H_RU (risPhaseMatrixComplex v) H_BR *ᵥ
        (A *ᵥ b))) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hsn : Complex.normSq s = 1 := by rw [Complex.normSq_eq_norm_sq, hs, one_pow]
  rw [hsmul, Complex.normSq_mul, hsn, one_mul, muRIS_quadForm_eq_normSq]

/-- Pointwise equivalence between `MURSINRThreshold` and `MURISQuadFeasible` for unit-modulus
symbols (`‖s u'‖ = 1`), `0 < U`, and `0 < σSq`. -/
theorem muRIS_sinr_iff_quadFeasible {U S : ℕ} (hU : 0 < U) {σSq : ℝ} (hσ : 0 < σSq)
    (c : Fin S → Fin U → Fin NBar → ℂ) (H_RU : Fin U → Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin S → Fin U → Fin N_RF → ℂ) {s : Fin U → ℂ} (hs : ∀ u', ‖s u'‖ = 1)
    (κ : Fin U → ℝ) (v : Fin M → ℂ) :
    MURSINRThreshold U S σSq c H_RU H_BR A b s κ v ↔
      MURISQuadFeasible U S σSq c H_RU H_BR A b κ v := by
  have hU_pos : (0 : ℝ) < U := Nat.cast_pos.mpr hU
  have hU_ne : (U : ℝ) ≠ 0 := hU_pos.ne'
  rw [murSINRThreshold_iff, muRISQuadFeasible_iff]
  refine forall₂_congr fun i u ↦ ?_
  rw [muSINR]
  simp_rw [normSq_smul_eq_quadForm v (c i u) (H_RU u) H_BR (A i) (b i _) (hs _)]
  let num : ℝ := (star v ⬝ᵥ
    muRISQuadMatrix (muRISVectorRepaired (c i u) (H_RU u) H_BR (A i) (b i u)) *ᵥ v).re
  let iui : ℝ := ∑ u' ∈ Finset.univ.erase u, (star v ⬝ᵥ
    muRISQuadMatrix (muRISVectorRepaired (c i u) (H_RU u) H_BR (A i) (b i u')) *ᵥ v).re
  have hiui_nn : 0 ≤ iui := Finset.sum_nonneg fun u' _ ↦ by
    rw [re_quadForm_muRISQuadMatrix]; exact Complex.normSq_nonneg _
  have hden_pos : 0 < (U : ℝ)⁻¹ * iui + σSq := by positivity
  rw [le_div_iff₀ hden_pos, ← mul_le_mul_iff_right₀ hU_pos]
  have hlhs : (U : ℝ) * (κ u * ((U : ℝ)⁻¹ * iui + σSq)) = κ u * (iui + (U : ℝ) * σSq) := by
    field_simp [hU_ne]
  have hrhs : (U : ℝ) * ((U : ℝ)⁻¹ * num) = num := by field_simp [hU_ne]
  rw [hlhs, hrhs]

private lemma rank_vecMulVec_star_le_one (v : Fin M → ℂ) :
    (Matrix.vecMulVec v (star v)).rank ≤ 1 := by
  let L : Matrix (Fin M) Unit ℂ := Matrix.of fun m _ ↦ v m
  let R : Matrix Unit (Fin M) ℂ := Matrix.of fun _ m ↦ star (v m)
  have hmul : Matrix.vecMulVec v (star v) = L * R := by
    ext m₁ m₂; simp [L, R, Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [hmul]
  exact (Matrix.rank_mul_le L R).trans
    ((min_le_left _ _).trans (by simpa using Matrix.rank_le_card_width L))

/-- Bidirectional equivalence between unit-modulus multi-user RIS phase feasibility
(`MURSINRThreshold`) and rank-one positive semidefinite unit-diagonal SDR feasibility
(`MURISSDRFeasible`). -/
theorem muRIS_sdr_equiv_sinr {U S : ℕ} (hU : 0 < U) {σSq : ℝ} (hσ : 0 < σSq)
    (c : Fin S → Fin U → Fin NBar → ℂ) (H_RU : Fin U → Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin S → Fin U → Fin N_RF → ℂ) {s : Fin U → ℂ} (hs : ∀ u', ‖s u'‖ = 1)
    (κ : Fin U → ℝ) :
    (∃ v : Fin M → ℂ, (∀ m, ‖v m‖ = 1) ∧ MURSINRThreshold U S σSq c H_RU H_BR A b s κ v) ↔
      (∃ Θ : Matrix (Fin M) (Fin M) ℂ, MURISSDRFeasible U S σSq c H_RU H_BR A b κ Θ) := by
  constructor
  · rintro ⟨v, hv, hsinr⟩
    have hquad := (muRIS_sinr_iff_quadFeasible hU hσ c H_RU H_BR A b hs κ v).mp hsinr
    let Θ : Matrix (Fin M) (Fin M) ℂ := Matrix.vecMulVec v (star v)
    refine ⟨Θ, ?_, rank_vecMulVec_star_le_one v, fun m ↦ ?_, fun i u ↦ ?_⟩
    · simpa only [Θ, star_star] using Matrix.posSemidef_vecMulVec_star_self (star v)
    · simp only [Θ, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def]
      rw [Complex.mul_conj', hv m, Complex.ofReal_one, one_pow]
    · simp only [Θ, muRIS_trace_outer_eq_quadForm]
      exact (muRISQuadFeasible_iff U S σSq c H_RU H_BR A b κ v).mp hquad i u
  · rintro ⟨Θ, hΘ, hrk, hdiag, hsdr⟩
    obtain ⟨v, hv, rfl⟩ := hΘ.exists_unit_norm_vecMulVec_of_rank_le_one hrk hdiag
    refine ⟨v, hv, (muRIS_sinr_iff_quadFeasible hU hσ c H_RU H_BR A b hs κ v).mpr ?_⟩
    intro i u
    simp_rw [← muRIS_trace_outer_eq_quadForm _ v]
    exact hsdr i u

end MultiUserRIS

/-- Non-degenerate `U = 2, S = 2, M = 2, N = 2, NBar = 2, N_RF = 2` witness confirming joint
inhabitability of `HasConstantModulus`, `HasCombinerConstantModulus`, `MURSINRThreshold`,
`MURISQuadFeasible`, and `MURISSDRFeasible` with non-zero IUI and nonreal `Θ`. -/
theorem muRIS_sdr_witness_two_by_two :
    ∃ (c : Fin 2 → Fin 2 → Fin 2 → ℂ) (H_RU : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (H_BR : Matrix (Fin 2) (Fin 2) ℂ) (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (b : Fin 2 → Fin 2 → Fin 2 → ℂ) (s : Fin 2 → ℂ) (κ : Fin 2 → ℝ)
      (v : Fin 2 → ℂ) (Θ : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i, HasConstantModulus (A i)) ∧ (∀ i, HasCombinerConstantModulus (c i)) ∧
      (∀ u, ‖s u‖ = 1) ∧ (∀ u, 0 < κ u) ∧ (∀ m, ‖v m‖ = 1) ∧
      MURSINRThreshold 2 2 (1 / 4) c H_RU H_BR A b s κ v ∧
      MURISQuadFeasible 2 2 (1 / 4) c H_RU H_BR A b κ v ∧
      MURISSDRFeasible 2 2 (1 / 4) c H_RU H_BR A b κ Θ ∧ Θ 0 1 = -Complex.I := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  let c₀ : Fin 2 → Fin 2 → ℂ := ![(r : ℂ) • ![1, 1], (r : ℂ) • ![1, -1]]
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := (r : ℂ) • Matrix.of ![![1, 1], ![1, -1]]
  let b₀ : Fin 2 → Fin 2 → ℂ := ![ ![1, 0], ![0, 1] ]
  let v : Fin 2 → ℂ := ![1, Complex.I]
  let Θ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec v (star v)
  have hr_sq' : (r : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [sq, ← Complex.ofReal_mul, show r * r = 2⁻¹ by simp [r, ← mul_inv, h2]]; norm_num
  have hA : HasConstantModulus A₀ := fun n j ↦ by
    fin_cases n <;> fin_cases j <;> simp [A₀, r]
  have hc : HasCombinerConstantModulus c₀ := fun u n ↦ by
    fin_cases u <;> fin_cases n <;> simp [c₀, r]
  have hv : ∀ m : Fin 2, ‖v m‖ = 1 := fun m ↦ by fin_cases m <;> simp [v]
  have hs : ∀ u : Fin 2, ‖(fun _ : Fin 2 ↦ (1 : ℂ)) u‖ = 1 := fun _ ↦ norm_one
  have hnorm_pair : ∀ u₁ u₂ : Fin 2, Complex.normSq (star (c₀ u₁) ⬝ᵥ
      ((cascadedChannel 1 (risPhaseMatrixComplex v) 1) *ᵥ (A₀ *ᵥ ((1 : ℂ) • b₀ u₂)))) =
      1 / 2 := by
    intro u₁ u₂
    have hdot : star (c₀ u₁) ⬝ᵥ
        ((cascadedChannel 1 (risPhaseMatrixComplex v) 1) *ᵥ (A₀ *ᵥ ((1 : ℂ) • b₀ u₂))) =
        if u₁ = u₂ then (2 : ℂ)⁻¹ * (1 + Complex.I) else (2 : ℂ)⁻¹ * (1 - Complex.I) := by
      rw [cascadedChannel_def, risPhaseMatrixComplex_def]
      fin_cases u₁ <;> fin_cases u₂ <;>
        simp [c₀, A₀, b₀, v, Fin.sum_univ_two, Matrix.mulVec, dotProduct] <;>
        ring_nf <;> simp [hr_sq'] <;> ring
    rw [hdot]
    split_ifs <;>
      norm_num [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_add,
        Complex.normSq_sub, Complex.normSq_one, Complex.normSq_I]
  have hsinr : MURSINRThreshold 2 2 (1 / 4) (fun _ ↦ c₀) (fun _ ↦ 1) 1 (fun _ ↦ A₀)
      (fun _ ↦ b₀) (fun _ ↦ 1) (fun _ ↦ 1 / 2) v := by
    intro i u
    rw [muSINR, hnorm_pair u u]
    have hsum : (∑ u' ∈ Finset.univ.erase u, Complex.normSq (star (c₀ u) ⬝ᵥ
        ((cascadedChannel 1 (risPhaseMatrixComplex v) 1) *ᵥ
          (A₀ *ᵥ ((1 : ℂ) • b₀ u'))))) = 1 / 2 := by
      rw [Finset.sum_congr rfl fun u' _ ↦ hnorm_pair u u', Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]; norm_num
    rw [hsum]; norm_num
  have hquad := (muRIS_sinr_iff_quadFeasible (by norm_num : 0 < 2) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun _ ↦ c₀) (fun _ ↦ 1) 1 (fun _ ↦ A₀) (fun _ ↦ b₀) hs (fun _ ↦ 1 / 2) v).mp hsinr
  have hsdr : MURISSDRFeasible 2 2 (1 / 4) (fun _ ↦ c₀) (fun _ ↦ 1) 1 (fun _ ↦ A₀)
      (fun _ ↦ b₀) (fun _ ↦ 1 / 2) Θ := by
    refine ⟨?_, rank_vecMulVec_star_le_one v, fun m ↦ ?_, fun i u ↦ ?_⟩
    · simpa only [Θ, star_star] using Matrix.posSemidef_vecMulVec_star_self (star v)
    · fin_cases m <;> simp [Θ, v, RCLike.star_def, Complex.I_mul_I]
    · simp only [Θ, muRIS_trace_outer_eq_quadForm]; exact hquad i u
  refine ⟨fun _ ↦ c₀, fun _ ↦ 1, 1, fun _ ↦ A₀, fun _ ↦ b₀, fun _ ↦ 1, fun _ ↦ 1 / 2, v, Θ,
    fun _ ↦ hA, fun _ ↦ hc, hs, fun _ ↦ by norm_num, hv, hsinr, hquad, hsdr, ?_⟩
  simp [Θ, v]

end Papers.arxiv_2603_12619
