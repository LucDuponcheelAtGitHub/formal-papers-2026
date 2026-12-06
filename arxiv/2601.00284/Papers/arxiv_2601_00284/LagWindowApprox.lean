module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neda Mohammadi, Soham Sarkar, Piotr
   Kokoszka, "Deep learning estimation of the spectral density of functional time series on
   large domains", arXiv:2601.00284 (v1), https://arxiv.org/abs/2601.00284. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00284.LagWindowCov
public import Papers.arxiv_2601_00284.UniversalApproximation

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lag-Window Spectral Density Approximation: Theorem 3 and Remark 2

This module formalizes Theorem 3 and Remark 2 of Neda
Mohammadi, Soham Sarkar, and Piotr Kokoszka, *"Deep learning estimation of the spectral density of
functional time series on large domains"* (`arXiv:2601.00284v1`, Section 3 and Appendix C):

* Truncated, Bartlett, and Parzen bias tail bounds under `HasLagWindowDecay`;
* `exists_lagWindow_neuralFieldProcess_integral_norm_lt`,
  `exists_lagWindow_neuralFieldProcess_integral_norm_literal_lt`,
  `exists_lagWindow_neuralFieldProcess_op_integral_norm_literal_lt`: Theorem 3
  in `(2π)⁻¹`-normalized kernel, literal unnormalized kernel, and Hilbert-Schmidt operator forms;
* `exists_lagWindow_neuralFieldProcess_integral_norm_lt_of_isCompact`: end-to-end Theorem 3 on
  compact spatial domains with continuous non-polynomial activation $\sigma$;
* `exists_real_lagWindow_neuralFieldProcess_integral_norm_lt`: real-valued Remark 1 specialization;
* `exists_lagWindow_neuralFieldProcess_along_bandwidth`: Theorem 3 along any admissible
  bandwidth sequence $q_n \to \infty$, $q_n / n \to 0$;
* `exists_lagWindow_neuralFieldProcess_integral_norm_sq_lt` and
  `exists_lagWindow_neuralFieldProcess_sub_lagWindow_lt`: Remark 2 squared-norm
  and truncated-target variants.

## Source correspondence

* `spectral_NN.tex` (Theorem 3.3, lines 682–695;
  Remark 3.2, lines 697–704; proof of Theorem 3.3, lines 1771–1872).

## Formalization Notes

None (the Theorem 3.3 proof discrepancy is isolated and repaired in `TheoremThreeErratum.lean`).
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

private theorem neg_pi_le_pi_lwa : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private theorem two_pi_pos_lwa : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
private theorem two_pi_mul_quarter_inv_lt {ε : ℝ} (hε : 0 < ε) :
    2 * Real.pi * (ε / (4 * Real.pi)) < ε := by
  field_simp [two_pi_pos_lwa.ne']; linarith

section TheoremThreeSection

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem natAbs_cast_div_le {q : ℕ} (hq : 1 ≤ q) {h : ℤ}
    (hh : h ∈ Finset.Icc (-(q : ℤ)) q) {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    (h.natAbs : ℝ) / (q : ℝ) ≤ (h.natAbs : ℝ) ^ α / (q : ℝ) ^ α := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hle_abs : h.natAbs ≤ q := by rw [Finset.mem_Icc] at hh; omega
  have hratio_le : (h.natAbs : ℝ) / (q : ℝ) ≤ 1 :=
    (div_le_one hq_pos).mpr (Nat.cast_le.mpr hle_abs)
  rcases eq_or_ne h 0 with rfl | hh0
  · simp [hα_pos.ne']
  · have hh_pos : 0 < (h.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hh0)
    have hrpow := Real.rpow_le_rpow_of_exponent_ge (div_pos hh_pos hq_pos) hratio_le hα_le
    rwa [Real.rpow_one, Real.div_rpow hh_pos.le hq_pos.le] at hrpow

private theorem abs_one_sub_bartlettKernel_le {q : ℕ} (hq : 1 ≤ q) {h : ℤ}
    (hh : h ∈ Finset.Icc (-(q : ℤ)) q) {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    |1 - bartlettKernel ((h : ℝ) / q)| ≤ (h.natAbs : ℝ) ^ α / (q : ℝ) ^ α := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have habs_eq : |((h : ℝ) / q)| = (h.natAbs : ℝ) / (q : ℝ) := by
    rw [abs_div, abs_of_pos hq_pos, ← Int.cast_abs]; simp
  have hle_one : |((h : ℝ) / q)| ≤ 1 := by
    rw [habs_eq, div_le_one hq_pos]; rw [Finset.mem_Icc] at hh
    exact_mod_cast (by omega : h.natAbs ≤ q)
  rw [bartlettKernel_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hle_one).elim,
    show 1 - (1 - |((h : ℝ) / q)|) = |((h : ℝ) / q)| by ring, abs_abs, habs_eq]
  exact natAbs_cast_div_le hq hh hα_pos hα_le

private theorem abs_one_sub_parzenKernel_le {q : ℕ} (hq : 1 ≤ q) {h : ℤ}
    (hh : h ∈ Finset.Icc (-(q : ℤ)) q) {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    |1 - parzenKernel ((h : ℝ) / q)| ≤ 6 * ((h.natAbs : ℝ) ^ α / (q : ℝ) ^ α) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have habs_eq : |((h : ℝ) / q)| = (h.natAbs : ℝ) / (q : ℝ) := by
    rw [abs_div, abs_of_pos hq_pos, ← Int.cast_abs]; simp
  have hle_one : |((h : ℝ) / q)| ≤ 1 := by
    rw [habs_eq, div_le_one hq_pos]; rw [Finset.mem_Icc] at hh
    exact_mod_cast (by omega : h.natAbs ≤ q)
  have h1 : |1 - parzenKernel ((h : ℝ) / q)| ≤ 6 * ((h.natAbs : ℝ) / (q : ℝ)) := by
    by_cases hhalf : |((h : ℝ) / q)| < 2⁻¹
    · rw [parzenKernel_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hhalf).elim,
        show 1 - (1 - 6 * |((h : ℝ) / q)| ^ 2 + 6 * |((h : ℝ) / q)| ^ 3) =
          6 * |((h : ℝ) / q)| ^ 2 * (1 - |((h : ℝ) / q)|) by ring,
        abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hle_one)), ← habs_eq]
      have ha0 : 0 ≤ |((h : ℝ) / q)| := abs_nonneg _
      nlinarith [sq_nonneg (|((h : ℝ) / q)| - 1)]
    · have ha : 2⁻¹ ≤ |((h : ℝ) / q)| := not_lt.mp hhalf
      rw [abs_of_nonneg (sub_nonneg.mpr (parzenKernel_le_one _)), ← habs_eq]
      linarith [parzenKernel_nonneg ((h : ℝ) / q)]
  exact h1.trans (mul_le_mul_of_nonneg_left (natAbs_cast_div_le hq hh hα_pos hα_le) (by norm_num))

private theorem hasLagWindowDecay_bias_tail (P : L2QProcess Q Ω μ) {ω : ℝ → ℝ} (C : ℝ)
    (hC : 0 < C) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : Summable fun h : ℤ ↦ (h.natAbs : ℝ) ^ α * (autocovOp P h).hilbertSchmidtNorm)
    (hbd : ∀ q : ℕ, 1 ≤ q → ∀ h ∈ Finset.Icc (-(q : ℤ)) q,
      |1 - ω ((h : ℝ) / q)| ≤ C * ((h.natAbs : ℝ) ^ α / (q : ℝ) ^ α))
    {η : ℝ} (hη : 0 < η) :
    ∃ q₂ : ℕ, 1 ≤ q₂ ∧ ∀ q ≥ q₂,
      (2 * Real.pi)⁻¹ * ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
        |1 - ω ((h : ℝ) / q)| * ‖autocovKernel P h‖ < η := by
  let Mα : ℝ := C * (∑' h : ℤ, (h.natAbs : ℝ) ^ α * ‖autocovKernel P h‖ + 1)
  have hMα : 0 < Mα := by
    have hnn : 0 ≤ ∑' h : ℤ, (h.natAbs : ℝ) ^ α * ‖autocovKernel P h‖ :=
      tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _)
    dsimp [Mα]; positivity
  have ht : Tendsto (fun q : ℕ ↦ ((q : ℝ) ^ α)⁻¹ * ((2 * Real.pi)⁻¹ * Mα)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Pi.inv_apply, zero_mul] using
      (Tendsto.inv_tendsto_atTop
        ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop)).mul_const
          ((2 * Real.pi)⁻¹ * Mα)
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.mp (ht.eventually_lt_const hη)
  refine ⟨max q₂ 1, le_max_right _ _, fun q hq ↦ ?_⟩
  have hq1 : 1 ≤ q := (le_max_right q₂ 1).trans hq
  have hs : Summable fun h : ℤ ↦ (h.natAbs : ℝ) ^ α * ‖autocovKernel P h‖ := by
    simpa only [hilbertSchmidtNorm_autocovOp] using hα_sum
  have hsum_α : ∑ h ∈ Finset.Icc (-(q : ℤ)) q, (h.natAbs : ℝ) ^ α * ‖autocovKernel P h‖ ≤
      ∑' h : ℤ, (h.natAbs : ℝ) ^ α * ‖autocovKernel P h‖ + 1 :=
    (hs.sum_le_tsum (Finset.Icc (-(q : ℤ)) q) fun h _ ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _)).trans (by linarith)
  have hle_sum : ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
      |1 - ω ((h : ℝ) / q)| * ‖autocovKernel P h‖ ≤ ((q : ℝ) ^ α)⁻¹ * Mα := by
    calc _ ≤ ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
          (C * ((q : ℝ) ^ α)⁻¹) * ((h.natAbs : ℝ) ^ α * ‖autocovKernel P h‖) :=
        Finset.sum_le_sum fun h hh ↦ (mul_le_mul_of_nonneg_right
          (hbd q hq1 h hh) (norm_nonneg _)).trans_eq
          (by rw [div_eq_mul_inv, mul_comm _ ((q : ℝ) ^ α)⁻¹]; ring)
      _ = (C * ((q : ℝ) ^ α)⁻¹) * ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
          (h.natAbs : ℝ) ^ α * ‖autocovKernel P h‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ (C * ((q : ℝ) ^ α)⁻¹) *
          (∑' h : ℤ, (h.natAbs : ℝ) ^ α * ‖autocovKernel P h‖ + 1) :=
        mul_le_mul_of_nonneg_left hsum_α (by positivity)
      _ = ((q : ℝ) ^ α)⁻¹ * Mα := by dsimp [Mα]; ring
  calc (2 * Real.pi)⁻¹ * ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
        |1 - ω ((h : ℝ) / q)| * ‖autocovKernel P h‖
      ≤ (2 * Real.pi)⁻¹ * (((q : ℝ) ^ α)⁻¹ * Mα) :=
        mul_le_mul_of_nonneg_left hle_sum (by positivity)
    _ = ((q : ℝ) ^ α)⁻¹ * ((2 * Real.pi)⁻¹ * Mα) := by ring
    _ < η := hq₂ q ((le_max_left q₂ 1).trans hq)

private theorem eventually_uniform_spectralDensityKernel_sub_lagWindow_lt
    (P : L2QProcess Q Ω μ) (hP : SummableAutocovKernel P) {ω : ℝ → ℝ}
    (hω : HasLagWindowDecay ω P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q ≥ q₀, ∀ θ : ℝ,
      ‖spectralDensityKernel P θ - lagWindowSpectralKernel ω q P θ‖ < δ := by
  have htail_lim : Tendsto (fun q : ℕ ↦ ∑' h : ℤ, if q < h.natAbs then ‖autocovKernel P h‖ else 0)
      atTop (nhds 0) := by
    have h0 := tendsto_tsum_of_dominated_convergence hP
      (f := fun q h ↦ if q < h.natAbs then ‖autocovKernel P h‖ else 0) (g := fun _ ↦ (0 : ℝ))
      (fun h ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨h.natAbs, fun q hq ↦ by
        simp [not_lt.mpr hq]⟩))
      (Eventually.of_forall fun q h ↦ by split_ifs <;> simp)
    simpa only [tsum_zero] using h0
  obtain ⟨q₁, hq₁⟩ := eventually_atTop.mp (htail_lim.eventually_lt_const (by positivity :
    0 < 2 * Real.pi * (δ / 2)))
  obtain ⟨hω_kern, hω_dec⟩ := (hasLagWindowDecay_iff ω P).mp hω
  have hbias_ex : ∃ q₂ : ℕ, 1 ≤ q₂ ∧ ∀ q ≥ q₂,
      (2 * Real.pi)⁻¹ * ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
        |1 - ω ((h : ℝ) / q)| * ‖autocovKernel P h‖ < δ / 2 := by
    rcases (isPaperLagWindowKernel_iff ω).mp hω_kern with rfl | rfl | rfl
    · refine ⟨1, le_rfl, fun q hq ↦ ?_⟩
      have h0 : ∑ h ∈ Finset.Icc (-(q : ℤ)) q, |1 - truncKernel ((h : ℝ) / q)| *
          ‖autocovKernel P h‖ = 0 := Finset.sum_eq_zero fun h hh ↦ by
        rw [Finset.mem_Icc] at hh
        have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
        have hle : |((h : ℝ) / q)| ≤ 1 := by
          rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos]; exact_mod_cast (abs_le.mpr hh)
        simp [truncKernel_apply, hle]
      rw [h0, mul_zero]; positivity
    · obtain ⟨α, ⟨hα_pos, hα_le⟩, hα_sum⟩ := hω_dec (Or.inl rfl)
      exact hasLagWindowDecay_bias_tail P 1 one_pos hα_pos hα_sum
        (fun q hq1 h hh ↦ (abs_one_sub_bartlettKernel_le hq1 hh hα_pos hα_le).trans_eq
          (one_mul _).symm) (half_pos hδ)
    · obtain ⟨α, ⟨hα_pos, hα_le⟩, hα_sum⟩ := hω_dec (Or.inr rfl)
      exact hasLagWindowDecay_bias_tail P 6 (by norm_num) hα_pos hα_sum
        (fun q hq1 h hh ↦ abs_one_sub_parzenKernel_le hq1 hh hα_pos hα_le) (half_pos hδ)
  obtain ⟨q₂, hq₂_one, hq₂⟩ := hbias_ex
  refine ⟨max q₁ q₂, le_trans hq₂_one (le_max_right _ _), fun q hq θ ↦ ?_⟩
  let S_q : L2QQ Q := ∑ h ∈ Finset.Icc (-(q : ℤ)) q, spectralWeight h θ • autocovKernel P h
  have htail_eq : spectralDensityKernel P θ - S_q =
      ∑' h : ↥(Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ, spectralWeight h.1 θ • autocovKernel P h.1 := by
    have hsp :=
      (summable_spectral_term hP θ).sum_add_tsum_compl (s := Finset.Icc (-(q : ℤ)) q)
    rw [(hasSum_spectralDensityKernel hP θ).tsum_eq] at hsp
    exact (eq_sub_of_add_eq' hsp).symm
  have htail_norm : ‖spectralDensityKernel P θ - S_q‖ < δ / 2 := by
    have hcsum : Summable fun h : ↥(Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ ↦
        ‖spectralWeight h.1 θ • autocovKernel P h.1‖ := by
      simp only [norm_smul, norm_spectralWeight]
      exact (hP.comp_injective Subtype.val_injective).mul_left (2 * Real.pi)⁻¹
    have htsum_eq : ∑' h : ↥(Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ,
        ‖spectralWeight h.1 θ • autocovKernel P h.1‖ = (2 * Real.pi)⁻¹ *
        ∑' h : ℤ, if q < h.natAbs then ‖autocovKernel P h‖ else 0 := by
      have h1 : (fun h : ↥(Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ ↦
          ‖spectralWeight h.1 θ • autocovKernel P h.1‖) =
          fun h ↦ (2 * Real.pi)⁻¹ * ‖autocovKernel P h.1‖ := funext fun h ↦ by
        rw [norm_smul, norm_spectralWeight]
      rw [h1, tsum_mul_left,
        tsum_subtype (Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ (fun h ↦ ‖autocovKernel P h‖)]
      congr 1; refine tsum_congr fun h ↦ ?_; rw [Set.indicator_apply]
      have hmem : h ∈ (Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ ↔ q < h.natAbs := by
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]; omega
      by_cases hq' : q < h.natAbs
      · have hm : h ∈ (Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ := hmem.mpr hq'
        simp only [hm, hq', ↓reduceIte]
      · have hm : h ∉ (Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ := mt hmem.mp hq'
        simp only [hm, hq', ↓reduceIte]
    rw [htail_eq]
    calc ‖∑' h : ↥(Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ,
          spectralWeight h.1 θ • autocovKernel P h.1‖
        ≤ ∑' h : ↥(Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ,
            ‖spectralWeight h.1 θ • autocovKernel P h.1‖ := norm_tsum_le_tsum_norm hcsum
      _ = (2 * Real.pi)⁻¹ * ∑' h : ℤ, if q < h.natAbs then ‖autocovKernel P h‖ else 0 := htsum_eq
      _ < (2 * Real.pi)⁻¹ * (2 * Real.pi * (δ / 2)) :=
          mul_lt_mul_of_pos_left (hq₁ q ((le_max_left q₁ q₂).trans hq)) (by positivity)
      _ = δ / 2 := by field_simp [two_pi_pos_lwa.ne']
  have hbias_norm : ‖S_q - lagWindowSpectralKernel ω q P θ‖ < δ / 2 := by
    have hdiff : S_q - lagWindowSpectralKernel ω q P θ = ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
        ((1 - ω ((h : ℝ) / q) : ℝ) : ℂ) • (spectralWeight h θ • autocovKernel P h) := by
      dsimp only [S_q]; rw [lagWindowSpectralKernel_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h _ ↦ by
        rw [tildeWeight_eq_mul_spectralWeight, smul_smul, ← sub_smul]; congr 1
        push_cast; ring
    have hle : ‖S_q - lagWindowSpectralKernel ω q P θ‖ ≤ (2 * Real.pi)⁻¹ *
        ∑ h ∈ Finset.Icc (-(q : ℤ)) q, |1 - ω ((h : ℝ) / q)| * ‖autocovKernel P h‖ := by
      rw [hdiff, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_smul, norm_spectralWeight]; ring_nf
      exact le_rfl
    exact hle.trans_lt (hq₂ q ((le_max_right q₁ q₂).trans hq))
  calc ‖spectralDensityKernel P θ - lagWindowSpectralKernel ω q P θ‖
      = ‖(spectralDensityKernel P θ - S_q) + (S_q - lagWindowSpectralKernel ω q P θ)‖ := by abel_nf
    _ ≤ ‖spectralDensityKernel P θ - S_q‖ + ‖S_q - lagWindowSpectralKernel ω q P θ‖ :=
        norm_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add htail_norm hbias_norm
    _ = δ := add_halves δ

private theorem exists_lagWindow_uniform_approx_core
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ω : ℝ → ℝ} (hω : HasLagWindowDecay ω P)
    {η : ℝ} (hη : 0 < η) :
    ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q ≥ q₀, ∃ N : NeuralFieldProcess kind σ Q Ω μ,
      (IsRealValuedProcess P → IsRealValuedProcess N.toL2QProcess ∧
        (∀ m h, |h| ≤ (N.L : ℤ) → star (N.g m h) = N.g m h) ∧
        (∀ m t ω, star (N.ξ m t ω) = N.ξ m t ω)) ∧
      (∀ θ : ℝ, ‖spectralDensityKernel P θ - lagWindowSpectralKernel ω q N.toL2QProcess θ‖ < η) ∧
      (∀ θ : ℝ, ‖lagWindowSpectralKernel ω q P θ -
        lagWindowSpectralKernel ω q N.toL2QProcess θ‖ < η) := by
  classical
  obtain ⟨q₀, hq₀_one, hq₀⟩ :=
    eventually_uniform_spectralDensityKernel_sub_lagWindow_lt P hP hω (half_pos hη)
  have hbuild : ∃ N_fam : ℕ → ℕ → NeuralFieldProcess kind σ Q Ω μ,
      (∀ M L, (N_fam M L).M = M ∧ (N_fam M L).L = L) ∧
      (IsRealValuedProcess P → ∀ M L, IsRealValuedProcess (N_fam M L).toL2QProcess ∧
        (∀ m h, |h| ≤ (L : ℤ) → star ((N_fam M L).g m h) = (N_fam M L).g m h) ∧
        (∀ m t ω, star ((N_fam M L).ξ m t ω) = (N_fam M L).ξ m t ω)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ M₀ L₀ : ℕ, ∀ M ≥ M₀, ∀ L ≥ L₀,
        ∀ h : ℤ, (autocovOp (N_fam M L).toL2QProcess h - autocovOp P h).hilbertSchmidtNorm ^ 2 <
          ε) := by
    by_cases hreal : IsRealValuedProcess P
    · obtain ⟨N_fam, hML, hR, hlim⟩ := exists_real_lag_sup_hilbertSchmidtNorm_sq_autocovOp_sub_lt
        hQ_meas hQ_fin P h0 hP hreal hUA
      exact ⟨N_fam, hML, fun _ M L ↦ hR M L, fun hε ↦ let ⟨M₀, L₀, hML₀⟩ := hlim hε;
        ⟨M₀, L₀, fun M h1 L h2 ↦ (hML₀ M h1 L h2).1⟩⟩
    · obtain ⟨N_fam, hML, hlim⟩ := exists_lag_sup_hilbertSchmidtNorm_sq_autocovOp_sub_lt
        hQ_meas hQ_fin P h0 hP hUA
      exact ⟨N_fam, hML, fun hr ↦ absurd hr hreal, fun hε ↦ let ⟨M₀, L₀, hML₀⟩ := hlim hε;
        ⟨M₀, L₀, fun M h1 L h2 ↦ (hML₀ M h1 L h2).1⟩⟩
  obtain ⟨N_fam, hML, hR, hlim⟩ := hbuild
  refine ⟨q₀, hq₀_one, fun q hq ↦ ?_⟩
  let r : ℝ := (η / 2) / ((2 * Real.pi)⁻¹ * (2 * (q : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  obtain ⟨M₀, L₀, hML₀⟩ := hlim (sq_pos_of_pos hr_pos)
  let N := N_fam M₀ L₀
  have hcov (h : ℤ) : ‖autocovKernel P h - autocovKernel N.toL2QProcess h‖ < r := by
    have hsq : ‖autocovKernel N.toL2QProcess h - autocovKernel P h‖ ^ 2 < r ^ 2 := by
      simpa only [autocovOp_def, ← kernelCLM_sub, hilbertSchmidtNorm_kernelCLM] using
        hML₀ M₀ le_rfl L₀ le_rfl h
    rw [norm_sub_rev]
    exact lt_of_pow_lt_pow_left₀ 2 hr_pos.le hsq
  have hdiff_q (θ : ℝ) : ‖lagWindowSpectralKernel ω q P θ -
      lagWindowSpectralKernel ω q N.toL2QProcess θ‖ < η / 2 := by
    have hcard : ((Finset.Icc (-(q : ℤ)) q).card : ℝ) = 2 * (q : ℝ) + 1 := by
      rw [Int.card_Icc, show (q : ℤ) + 1 - -(q : ℤ) = (2 * q + 1 : ℕ) by omega, Int.toNat_natCast]
      push_cast; ring
    have hsum : lagWindowSpectralKernel ω q P θ - lagWindowSpectralKernel ω q N.toL2QProcess θ =
        ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
          tildeWeight ω q h θ • (autocovKernel P h - autocovKernel N.toL2QProcess h) := by
      rw [lagWindowSpectralKernel_def, lagWindowSpectralKernel_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h _ ↦ (smul_sub _ _ _).symm
    have hne : (Finset.Icc (-(q : ℤ)) q).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hlt_sum : ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
          ‖tildeWeight ω q h θ‖ * ‖autocovKernel P h - autocovKernel N.toL2QProcess h‖ <
        ∑ _h ∈ Finset.Icc (-(q : ℤ)) q, (2 * Real.pi)⁻¹ * r := by
      refine Finset.sum_lt_sum_of_nonempty hne fun h _ ↦ ?_
      have hw1 : ‖tildeWeight ω q h θ‖ ≤ (2 * Real.pi)⁻¹ := by
        rw [norm_tildeWeight]
        simpa only [mul_one, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left
          (norm_le_one_of_isPaperLagWindowKernel ((hasLagWindowDecay_iff ω P).mp hω).1
            ((h : ℝ) / q)) (by positivity)
      exact mul_lt_mul' hw1 (hcov h) (norm_nonneg _) (by positivity)
    rw [hsum]
    refine (norm_sum_le _ _).trans_lt ?_
    simp_rw [norm_smul]
    refine hlt_sum.trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    dsimp [r]; field_simp [two_pi_pos_lwa.ne']
  refine ⟨N, fun hr ↦ ?_, fun θ ↦ ?_, fun θ ↦ (hdiff_q θ).trans (half_lt_self hη)⟩
  · obtain ⟨h1, h2, h3⟩ := hR hr M₀ L₀
    exact ⟨h1, fun m h hh ↦ h2 m h ((hML M₀ L₀).2 ▸ hh), h3⟩
  · calc ‖spectralDensityKernel P θ - lagWindowSpectralKernel ω q N.toL2QProcess θ‖
        = ‖(spectralDensityKernel P θ - lagWindowSpectralKernel ω q P θ) +
            (lagWindowSpectralKernel ω q P θ - lagWindowSpectralKernel ω q N.toL2QProcess θ)‖ :=
          by abel_nf
      _ ≤ ‖spectralDensityKernel P θ - lagWindowSpectralKernel ω q P θ‖ +
            ‖lagWindowSpectralKernel ω q P θ - lagWindowSpectralKernel ω q N.toL2QProcess θ‖ :=
          norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add (hq₀ q hq θ) (hdiff_q θ)
      _ = η := add_halves η

private theorem intervalIntegral_norm_lt_of_pointwise_lt {f g : ℝ → L2QQ Q}
    (hf : Continuous f) (hg : Continuous g) {η ε : ℝ}
    (hη_lt : 2 * Real.pi * η < ε) (hpt : ∀ θ : ℝ, ‖f θ - g θ‖ < η) :
    (∫ θ in (-Real.pi)..Real.pi, ‖f θ - g θ‖) < ε := by
  have hint := (hf.sub hg).norm.intervalIntegrable (μ := volume) (-Real.pi) Real.pi
  refine (intervalIntegral.integral_mono_on neg_pi_le_pi_lwa hint
    intervalIntegrable_const fun θ _ ↦ (hpt θ).le).trans_lt ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  exact hη_lt

private theorem intervalIntegral_norm_sq_lt_of_pointwise_lt {f g : ℝ → L2QQ Q}
    (hf : Continuous f) (hg : Continuous g) {η ε : ℝ}
    (hη_lt : 2 * Real.pi * η ^ 2 < ε) (hpt : ∀ θ : ℝ, ‖f θ - g θ‖ < η) :
    (∫ θ in (-Real.pi)..Real.pi, ‖f θ - g θ‖ ^ 2) < ε := by
  have hint := ((hf.sub hg).norm.pow 2).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
  refine (intervalIntegral.integral_mono_on neg_pi_le_pi_lwa hint
    intervalIntegrable_const fun θ _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hpt θ).le 2).trans_lt ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  exact hη_lt

/-- **Theorem 3.3 (normalized `(2π)⁻¹` form)**: under Assumptions 2.1, 3.1, and 3.3
(`SummableAutocovKernel P`, `HasUniversalApprox kind σ Q`, `HasLagWindowDecay ω P`), for every
$\varepsilon > 0$ there exist $q \ge 1$ and a `NeuralFieldProcess` $N$ satisfying Assumption 3.2
such that $\int_{-\pi}^\pi \|f^X(\theta) - \frac{1}{2\pi}\sum_{|h|\le q}
\omega(h/q) c_h^N e^{-\mi h \theta}\|_{\mathcal{S}}\, d\theta < \varepsilon$. -/
theorem exists_lagWindow_neuralFieldProcess_integral_norm_lt
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ω : ℝ → ℝ} (hω : HasLagWindowDecay ω P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (N : NeuralFieldProcess kind σ Q Ω μ), 1 ≤ q ∧
      (∫ θ in (-Real.pi)..Real.pi,
        ‖spectralDensityKernel P θ - lagWindowSpectralKernel ω q N.toL2QProcess θ‖) < ε := by
  let η : ℝ := ε / (4 * Real.pi)
  have hη_lt : 2 * Real.pi * η < ε := two_pi_mul_quarter_inv_lt hε
  obtain ⟨q₀, hq₀, hN⟩ :=
    exists_lagWindow_uniform_approx_core hQ_meas hQ_fin P h0 hP hUA hω (by positivity : 0 < η)
  obtain ⟨N, -, hpt, -⟩ := hN q₀ le_rfl
  exact ⟨q₀, N, hq₀, intervalIntegral_norm_lt_of_pointwise_lt
    (continuous_spectralDensityKernel hP) (continuous_lagWindowSpectralKernel ω q₀ N.toL2QProcess)
    hη_lt hpt⟩

/-- **Theorem 3.3 (literal unnormalized form)**: exact formalization of lines
682–695 of `spectral_NN.tex`:
$\int_{-\pi}^\pi \|f^X(\theta) - \sum_{|h|\le q} \omega(h/q) c_h^{\mathfrak{X}} e^{-\mi h \theta}
\|_{\mathcal{S}}\, d\theta < \varepsilon$, obtained by rescaling latent scores via
`NeuralFieldProcess.scaleScores`. -/
theorem exists_lagWindow_neuralFieldProcess_integral_norm_literal_lt
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ω : ℝ → ℝ} (hω : HasLagWindowDecay ω P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (N : NeuralFieldProcess kind σ Q Ω μ), 1 ≤ q ∧
      (∫ θ in (-Real.pi)..Real.pi,
        ‖spectralDensityKernel P θ - literalLagWindowSumKernel ω q N.toL2QProcess θ‖) < ε := by
  let η : ℝ := ε / (4 * Real.pi)
  have hη_lt : 2 * Real.pi * η < ε := two_pi_mul_quarter_inv_lt hε
  obtain ⟨q₀, hq₀, hN⟩ :=
    exists_lagWindow_uniform_approx_core hQ_meas hQ_fin P h0 hP hUA hω (by positivity : 0 < η)
  obtain ⟨N, -, hpt, -⟩ := hN q₀ le_rfl
  let N' := N.scaleScores (Real.sqrt (2 * Real.pi))⁻¹
  refine ⟨q₀, N', hq₀, intervalIntegral_norm_lt_of_pointwise_lt
    (continuous_spectralDensityKernel hP)
    (continuous_literalLagWindowSumKernel ω q₀ N'.toL2QProcess) hη_lt fun θ ↦ ?_⟩
  rw [literalLagWindowSumKernel_scaleScores_inv_sqrt_two_pi]; exact hpt θ

/-- **Theorem 3.3 (Hilbert-Schmidt operator norm)**:
$\int_{-\pi}^\pi \|F^X(\theta) - \sum_{|h|\le q} \omega(h/q) C_h^{\mathfrak{X}} e^{-\mi h \theta}
\|_{\mathcal{S}}\, d\theta < \varepsilon$. -/
theorem exists_lagWindow_neuralFieldProcess_op_integral_norm_literal_lt
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ω : ℝ → ℝ} (hω : HasLagWindowDecay ω P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (N : NeuralFieldProcess kind σ Q Ω μ), 1 ≤ q ∧
      (∫ θ in (-Real.pi)..Real.pi,
        (spectralDensityOp P θ - literalLagWindowSumOp ω q N.toL2QProcess θ).hilbertSchmidtNorm) <
        ε := by
  obtain ⟨q, N, hq, hlt⟩ :=
    exists_lagWindow_neuralFieldProcess_integral_norm_literal_lt hQ_meas hQ_fin P h0 hP hUA hω hε
  refine ⟨q, N, hq, ?_⟩
  simpa only [spectralDensityOp_def, literalLagWindowSumOp_def, ← kernelCLM_sub,
    hilbertSchmidtNorm_kernelCLM] using hlt

/-- **Theorem 3.3 on compact spatial domains** with continuous non-polynomial
activation $\sigma$ (combining Proposition A.1 and Theorem 3.3). -/
theorem exists_lagWindow_neuralFieldProcess_integral_norm_lt_of_isCompact
    (hQ : IsCompact Q) [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ)
    (h0 : IsMeanZeroWeaklyStationary P) (hP : SummableAutocovKernel P) (kind : ArchKind)
    {σ : ℝ → ℝ} (hσ_cont : Continuous σ) (hσ_nonpoly : ∀ p : Polynomial ℝ, σ ≠ fun x ↦ p.eval x)
    {ω : ℝ → ℝ} (hω : HasLagWindowDecay ω P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (N : NeuralFieldProcess kind σ Q Ω μ), 1 ≤ q ∧
      (∫ θ in (-Real.pi)..Real.pi,
        ‖spectralDensityKernel P θ - lagWindowSpectralKernel ω q N.toL2QProcess θ‖) < ε ∧
      (∃ N' : NeuralFieldProcess kind σ Q Ω μ,
        (∫ θ in (-Real.pi)..Real.pi,
          ‖spectralDensityKernel P θ - literalLagWindowSumKernel ω q N'.toL2QProcess θ‖) < ε) := by
  have hQ_fin : qMeasure Q Set.univ < ∞ := by
    rw [qMeasure_def, Measure.restrict_apply_univ]; exact hQ.measure_lt_top
  have hUA := hasUniversalApprox_of_continuous_nonpoly kind hQ hσ_cont hσ_nonpoly
  let η : ℝ := ε / (4 * Real.pi)
  have hη_lt : 2 * Real.pi * η < ε := two_pi_mul_quarter_inv_lt hε
  obtain ⟨q₀, hq₀, hN⟩ := exists_lagWindow_uniform_approx_core
    hQ.measurableSet hQ_fin P h0 hP hUA hω (by positivity : 0 < η)
  obtain ⟨N, -, hpt, -⟩ := hN q₀ le_rfl
  let N' := N.scaleScores (Real.sqrt (2 * Real.pi))⁻¹
  refine ⟨q₀, N, hq₀, intervalIntegral_norm_lt_of_pointwise_lt (continuous_spectralDensityKernel hP)
    (continuous_lagWindowSpectralKernel ω q₀ N.toL2QProcess) hη_lt hpt,
    N', intervalIntegral_norm_lt_of_pointwise_lt (continuous_spectralDensityKernel hP)
    (continuous_literalLagWindowSumKernel ω q₀ N'.toL2QProcess) hη_lt fun θ ↦ by
      rw [literalLagWindowSumKernel_scaleScores_inv_sqrt_two_pi]; exact hpt θ⟩

/-- **Theorem 3.3 + Remark 3.1**: when $X_t$ is real-valued,
the approximating `NeuralFieldProcess` can simultaneously be taken real-valued (real layers
`N.g`, real scores `N.ξ`, and `IsRealValuedProcess N.toL2QProcess`) for both the normalized and
literal unnormalized forms. -/
theorem exists_real_lagWindow_neuralFieldProcess_integral_norm_lt
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (hreal : IsRealValuedProcess P) {kind : ArchKind}
    {σ : ℝ → ℝ} (hUA : HasUniversalApprox kind σ Q) {ω : ℝ → ℝ} (hω : HasLagWindowDecay ω P)
    {ε : ℝ} (hε : 0 < ε) :
    (∃ (q : ℕ) (N : NeuralFieldProcess kind σ Q Ω μ), 1 ≤ q ∧
      IsRealValuedProcess N.toL2QProcess ∧
      (∀ m h, |h| ≤ (N.L : ℤ) → star (N.g m h) = N.g m h) ∧
      (∀ m t ω', star (N.ξ m t ω') = N.ξ m t ω') ∧
      (∫ θ in (-Real.pi)..Real.pi,
        ‖spectralDensityKernel P θ - lagWindowSpectralKernel ω q N.toL2QProcess θ‖) < ε) ∧
    (∃ (q : ℕ) (N' : NeuralFieldProcess kind σ Q Ω μ), 1 ≤ q ∧
      IsRealValuedProcess N'.toL2QProcess ∧
      (∀ m h, |h| ≤ (N'.L : ℤ) → star (N'.g m h) = N'.g m h) ∧
      (∀ m t ω', star (N'.ξ m t ω') = (N'.ξ m t ω')) ∧
      (∫ θ in (-Real.pi)..Real.pi,
        ‖spectralDensityKernel P θ - literalLagWindowSumKernel ω q N'.toL2QProcess θ‖) < ε) := by
  let η : ℝ := ε / (4 * Real.pi)
  have hη_lt : 2 * Real.pi * η < ε := two_pi_mul_quarter_inv_lt hε
  obtain ⟨q₀, hq₀, hN⟩ :=
    exists_lagWindow_uniform_approx_core hQ_meas hQ_fin P h0 hP hUA hω (by positivity : 0 < η)
  obtain ⟨N, hR, hpt, -⟩ := hN q₀ le_rfl
  obtain ⟨hR1, hR2, hR3⟩ := hR hreal
  have h1 := intervalIntegral_norm_lt_of_pointwise_lt (continuous_spectralDensityKernel hP)
    (continuous_lagWindowSpectralKernel ω q₀ N.toL2QProcess) hη_lt hpt
  let N' := N.scaleScores (Real.sqrt (2 * Real.pi))⁻¹
  obtain ⟨hR1', hR2', hR3'⟩ :=
    N.isRealValuedProcess_scaleScores (Real.sqrt (2 * Real.pi))⁻¹ hR2 hR3
  have h2 := intervalIntegral_norm_lt_of_pointwise_lt (continuous_spectralDensityKernel hP)
    (continuous_literalLagWindowSumKernel ω q₀ N'.toL2QProcess) hη_lt fun θ ↦ by
      rw [literalLagWindowSumKernel_scaleScores_inv_sqrt_two_pi]; exact hpt θ
  exact ⟨⟨q₀, N, hq₀, hR1, hR2, hR3, h1⟩, ⟨q₀, N', hq₀, hR1', hR2', hR3', h2⟩⟩

/-- **Theorem 3.3 along any admissible bandwidth sequence** $q_n \to \infty$,
$q_n / n \to 0$ (`IsAdmissibleBandwidthSeq`): for sufficiently large $n$, both the normalized and
literal unnormalized approximations hold with bandwidth $q_n$. -/
theorem exists_lagWindow_neuralFieldProcess_along_bandwidth
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ω : ℝ → ℝ} (hω : HasLagWindowDecay ω P)
    {qSeq : ℕ → ℕ} (hqSeq : IsAdmissibleBandwidthSeq qSeq) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ qSeq n ∧ ∃ N : NeuralFieldProcess kind σ Q Ω μ,
      (∫ θ in (-Real.pi)..Real.pi,
        ‖spectralDensityKernel P θ - lagWindowSpectralKernel ω (qSeq n) N.toL2QProcess θ‖) < ε ∧
      (∫ θ in (-Real.pi)..Real.pi, ‖spectralDensityKernel P θ -
        literalLagWindowSumKernel ω (qSeq n) (N.scaleScores
          (Real.sqrt (2 * Real.pi))⁻¹).toL2QProcess θ‖) < ε := by
  let η : ℝ := ε / (4 * Real.pi)
  have hη_lt : 2 * Real.pi * η < ε := two_pi_mul_quarter_inv_lt hε
  obtain ⟨q₀, hq₀, hN⟩ :=
    exists_lagWindow_uniform_approx_core hQ_meas hQ_fin P h0 hP hUA hω (by positivity : 0 < η)
  refine (((isAdmissibleBandwidthSeq_iff qSeq).mp hqSeq).1.eventually_ge_atTop q₀).mono fun n hn ↦
    ⟨hq₀.trans hn, ?_⟩
  obtain ⟨N, -, hpt, -⟩ := hN (qSeq n) hn
  refine ⟨N, intervalIntegral_norm_lt_of_pointwise_lt (continuous_spectralDensityKernel hP)
    (continuous_lagWindowSpectralKernel ω (qSeq n) N.toL2QProcess) hη_lt hpt,
    intervalIntegral_norm_lt_of_pointwise_lt (continuous_spectralDensityKernel hP)
    (continuous_literalLagWindowSumKernel ω (qSeq n) (N.scaleScores
      (Real.sqrt (2 * Real.pi))⁻¹).toL2QProcess) hη_lt fun θ ↦ by
      rw [literalLagWindowSumKernel_scaleScores_inv_sqrt_two_pi]; exact hpt θ⟩

/-- **Remark 3.2 (squared Hilbert-Schmidt norm variant)**:
$\int_{-\pi}^\pi \|f^X(\theta) - \hat{f}_{\omega, q}^{\mathfrak{X}}(\theta)\|_{\mathcal{S}}^2\,
d\theta < \varepsilon$ (both normalized and literal unnormalized forms). -/
theorem exists_lagWindow_neuralFieldProcess_integral_norm_sq_lt
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ω : ℝ → ℝ} (hω : HasLagWindowDecay ω P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (N N' : NeuralFieldProcess kind σ Q Ω μ), 1 ≤ q ∧
      (∫ θ in (-Real.pi)..Real.pi,
        ‖spectralDensityKernel P θ - lagWindowSpectralKernel ω q N.toL2QProcess θ‖ ^ 2) < ε ∧
      (∫ θ in (-Real.pi)..Real.pi,
        ‖spectralDensityKernel P θ - literalLagWindowSumKernel ω q N'.toL2QProcess θ‖ ^ 2) <
        ε := by
  let η : ℝ := Real.sqrt (ε / (4 * Real.pi))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hη_sq : 2 * Real.pi * η ^ 2 < ε := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [two_pi_pos_lwa.ne']; linarith
  obtain ⟨q₀, hq₀, hN⟩ := exists_lagWindow_uniform_approx_core hQ_meas hQ_fin P h0 hP hUA hω hη
  obtain ⟨N, -, hpt, -⟩ := hN q₀ le_rfl
  let N' := N.scaleScores (Real.sqrt (2 * Real.pi))⁻¹
  refine ⟨q₀, N, N', hq₀,
    intervalIntegral_norm_sq_lt_of_pointwise_lt (continuous_spectralDensityKernel hP)
      (continuous_lagWindowSpectralKernel ω q₀ N.toL2QProcess) hη_sq hpt,
    intervalIntegral_norm_sq_lt_of_pointwise_lt (continuous_spectralDensityKernel hP)
      (continuous_literalLagWindowSumKernel ω q₀ N'.toL2QProcess) hη_sq fun θ ↦ by
        rw [literalLagWindowSumKernel_scaleScores_inv_sqrt_two_pi]; exact hpt θ⟩

/-- **Remark 3.2 (truncated-$C_h^X$ target variants for arbitrary $q$)**:
replacing $f^X(\theta)$ by the finite lag-window sum of $P$, both the $L^1$-norm and squared-$L^2$
distances (in both normalized and literal unnormalized forms) can be made $< \varepsilon$ for
every bandwidth $q : \mathbb{N}$. -/
theorem exists_lagWindow_neuralFieldProcess_sub_lagWindow_lt
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ω : ℝ → ℝ} (hω : IsPaperLagWindowKernel ω)
    (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : NeuralFieldProcess kind σ Q Ω μ,
      (∫ θ in (-Real.pi)..Real.pi,
        ‖lagWindowSpectralKernel ω q P θ - lagWindowSpectralKernel ω q N.toL2QProcess θ‖) < ε ∧
      (∫ θ in (-Real.pi)..Real.pi, ‖lagWindowSpectralKernel ω q P θ -
        lagWindowSpectralKernel ω q N.toL2QProcess θ‖ ^ 2) < ε ∧
      (∫ θ in (-Real.pi)..Real.pi, ‖literalLagWindowSumKernel ω q P θ -
        literalLagWindowSumKernel ω q N.toL2QProcess θ‖) < ε ∧
      (∫ θ in (-Real.pi)..Real.pi, ‖literalLagWindowSumKernel ω q P θ -
        literalLagWindowSumKernel ω q N.toL2QProcess θ‖ ^ 2) < ε := by
  let η : ℝ := min (ε / (4 * Real.pi ^ 2)) (Real.sqrt (ε / (8 * Real.pi ^ 3)))
  have hη : 0 < η := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨N_fam, -, hlim⟩ :=
    exists_lag_sup_hilbertSchmidtNorm_sq_autocovOp_sub_lt hQ_meas hQ_fin P h0 hP hUA
  let r : ℝ := η / ((2 * (q : ℝ) + 1) + 1)
  have hr : 0 < r := by positivity
  obtain ⟨M₀, L₀, hML₀⟩ := hlim (sq_pos_of_pos hr)
  let N := N_fam M₀ L₀
  have hcov (h : ℤ) : ‖autocovKernel P h - autocovKernel N.toL2QProcess h‖ < r := by
    have hsq : ‖autocovKernel N.toL2QProcess h - autocovKernel P h‖ ^ 2 < r ^ 2 := by
      simpa only [autocovOp_def, ← kernelCLM_sub, hilbertSchmidtNorm_kernelCLM] using
        (hML₀ M₀ le_rfl L₀ le_rfl).1 h
    rw [norm_sub_rev]; exact lt_of_pow_lt_pow_left₀ 2 hr.le hsq
  have hpt_lit (θ : ℝ) :
      ‖literalLagWindowSumKernel ω q P θ - literalLagWindowSumKernel ω q N.toL2QProcess θ‖ < η := by
    have hcard : ((Finset.Icc (-(q : ℤ)) q).card : ℝ) = 2 * (q : ℝ) + 1 := by
      rw [Int.card_Icc, show (q : ℤ) + 1 - -(q : ℤ) = (2 * q + 1 : ℕ) by omega, Int.toNat_natCast]
      push_cast; ring
    have hsum : literalLagWindowSumKernel ω q P θ -
        literalLagWindowSumKernel ω q N.toL2QProcess θ = ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
          ((ω ((h : ℝ) / q) : ℝ) : ℂ) • (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) •
            (autocovKernel P h - autocovKernel N.toL2QProcess h)) := by
      rw [literalLagWindowSumKernel_def, literalLagWindowSumKernel_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h _ ↦ by rw [← smul_sub, ← smul_sub]
    have hne : (Finset.Icc (-(q : ℤ)) q).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hlt : ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
          ‖((ω ((h : ℝ) / q) : ℝ) : ℂ) • (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) •
            (autocovKernel P h - autocovKernel N.toL2QProcess h))‖ <
        ∑ _h ∈ Finset.Icc (-(q : ℤ)) q, r := by
      refine Finset.sum_lt_sum_of_nonempty hne fun h _ ↦ ?_
      have hexp : ‖Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [norm_smul, norm_smul, hexp, one_mul, Complex.norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (norm_le_one_of_isPaperLagWindowKernel hω _)).trans_lt (hcov h)
    rw [hsum]; refine (norm_sum_le _ _).trans_lt (hlt.trans_le ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hcard]; dsimp [r]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hη.le]
  have hpt_norm (θ : ℝ) :
      ‖lagWindowSpectralKernel ω q P θ - lagWindowSpectralKernel ω q N.toL2QProcess θ‖ <
        (2 * Real.pi)⁻¹ * η := by
    rw [lagWindowSpectralKernel_eq_inv_two_pi_smul_literal,
      lagWindowSpectralKernel_eq_inv_two_pi_smul_literal, ← smul_sub, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg two_pi_pos_lwa.le]
    exact mul_lt_mul_of_pos_left (hpt_lit θ) (by positivity)
  have hpi_gt1 : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hη1 : η ≤ ε / (4 * Real.pi ^ 2) := min_le_left _ _
  have hη2 : η ^ 2 ≤ ε / (8 * Real.pi ^ 3) :=
    (pow_le_pow_left₀ hη.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  have h3 : 2 * Real.pi * η < ε := by
    calc 2 * Real.pi * η ≤ 2 * Real.pi * (ε / (4 * Real.pi ^ 2)) :=
          mul_le_mul_of_nonneg_left hη1 two_pi_pos_lwa.le
      _ = ε / (2 * Real.pi) := by field_simp [Real.pi_pos.ne']; ring
      _ < ε := div_lt_self hε hpi_gt1
  have h4 : 2 * Real.pi * η ^ 2 < ε := by
    calc 2 * Real.pi * η ^ 2 ≤ 2 * Real.pi * (ε / (8 * Real.pi ^ 3)) :=
          mul_le_mul_of_nonneg_left hη2 two_pi_pos_lwa.le
      _ = ε / (4 * Real.pi ^ 2) := by field_simp [Real.pi_pos.ne']; ring
      _ < ε := div_lt_self hε (by nlinarith [Real.two_le_pi])
  have h1 : 2 * Real.pi * ((2 * Real.pi)⁻¹ * η) < ε := by
    calc 2 * Real.pi * ((2 * Real.pi)⁻¹ * η) = η := by field_simp [two_pi_pos_lwa.ne']
      _ < 2 * Real.pi * η := lt_mul_of_one_lt_left hη hpi_gt1
      _ < ε := h3
  have h2 : 2 * Real.pi * ((2 * Real.pi)⁻¹ * η) ^ 2 < ε := by
    have hsq_lt : ((2 * Real.pi)⁻¹ * η) ^ 2 < η ^ 2 := by
      have hpos : 0 < (2 * Real.pi)⁻¹ * η := by positivity
      have hle1 : (2 * Real.pi)⁻¹ * η < η :=
        mul_lt_of_lt_one_left hη (inv_lt_one_of_one_lt₀ hpi_gt1)
      nlinarith
    exact (mul_lt_mul_of_pos_left hsq_lt two_pi_pos_lwa).trans h4
  exact ⟨N,
    intervalIntegral_norm_lt_of_pointwise_lt (continuous_lagWindowSpectralKernel ω q P)
      (continuous_lagWindowSpectralKernel ω q N.toL2QProcess) h1 hpt_norm,
    intervalIntegral_norm_sq_lt_of_pointwise_lt (continuous_lagWindowSpectralKernel ω q P)
      (continuous_lagWindowSpectralKernel ω q N.toL2QProcess) h2 hpt_norm,
    intervalIntegral_norm_lt_of_pointwise_lt (continuous_literalLagWindowSumKernel ω q P)
      (continuous_literalLagWindowSumKernel ω q N.toL2QProcess) h3 hpt_lit,
    intervalIntegral_norm_sq_lt_of_pointwise_lt (continuous_literalLagWindowSumKernel ω q P)
      (continuous_literalLagWindowSumKernel ω q N.toL2QProcess) h4 hpt_lit⟩

end TheoremThreeSection

end Papers.arxiv_2601_00284
