module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiaosheng Zhang, Lin Zhou, Xuelong Li,
   "Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance
   Constraints", arXiv:2609.24675 (v2), https://arxiv.org/abs/2609.24675v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_24675.LowFreqExpansion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Papers.arxiv_2609_24675.BlockCharFunBounds
import Papers.arxiv_2609_24675.Desmoothing
import Papers.arxiv_2609_24675.LLRAsymptotics

/-!
# Medium/High-Frequency Fourier Bounds, Equation (B), and PPM Variational Distance

This module completes the multi-band Fourier analysis of the smoothed Laplace-kernel error and
establishes the $O(n^{-1/2})$ Gaussian approximation for the variational distance of the
pulse-position modulation (PPM) warden output distribution under standard Lean axioms.

## Main declarations

* `proposition2_medLowFreq_bound`: $O(m^{-1})$ smoothed Fourier error bound on the medium-low
  frequency band $d\sqrt{\log m} < |t| \le u_0 \sqrt{m}$.
* `proposition3_contraction_bound`: $O(e^{-c_3 m})$ smoothed Fourier error bound on the uniform
  contraction band $u_0 \sqrt{m} < |t| \le \sqrt{k m \log m}$.
* `proposition4_highFreq_bound`: explicit $12 / m$ smoothed Fourier error bound on the
  high-frequency tail $|t| > \sqrt{k m \log m}$ for $k \ge 1$ and $m \ge 2$.
* `smoothed_fourier_error_le`, `llrSum_laplaceKernel_approx`: $O(m^{-1})$ total smoothed Fourier
  error via the four-band frequency decomposition and $O(m^{-1})$ desmoothed Laplace-kernel
  approximation between $L_{m,\ell}$ and $N_{m,\ell}$.
* `ppmBlockProd_tv_approx`, `theorem1_ppm_tv_approx`, `theorem1_ppm_tv_approx_div`: blockwise
  $O(m^{-1})$ and full-blocklength $O(n^{-1/2})$ Gaussian $Q$-function approximations for
  $\mathbb{V}(P_{Z,\mathrm{PPM}}^{n,\ell}, Q_0^{\otimes n})$.

## Source correspondence

`latex_0920.tex` (`arXiv:2609.24675v2`):
* Section II.D: `theorem1_ppm_tv_approx` (Theorem 1) and `theorem1_ppm_tv_approx_div`.
* Section III.D–E:
  `proposition2_medLowFreq_bound` (Proposition 2), `proposition3_contraction_bound`
  (Proposition 3), `proposition4_highFreq_bound` (Proposition 4), `smoothed_fourier_error_le`,
  and `llrSum_laplaceKernel_approx` (Equation (B)).
* Section III.F: `ppmBlockProd_tv_approx` and proof of Theorem 1.
* Appendix C.2, Appendix D.2,
  and Appendix E: proofs of Propositions 2, 3, and 4.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2609_24675

/-! ### Characteristic-function power bridge and elementary density bounds -/

section Prelims

private lemma measurable_llrSum_local {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) :
    Measurable (llrSum C m l hm) :=
  measurable_of_countable _

private lemma charFun_llrSumLaw_eq_pow_sum {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) (t : ℝ) :
    MeasureTheory.charFun (llrSumLaw C m l hm) t =
      (∑ z : Fin m → Z,
        ((midpointBlockPMF C m hm z).toReal : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (llrBlock C m hm z : ℂ))) ^ l := by
  rw [charFun_apply_real, llrSumLaw_def,
    integral_map (measurable_llrSum_local C m l hm).aemeasurable (by fun_prop),
    integral_fintype Integrable.of_finite, ← charFun_llrSum_eq_pow C m l hm t]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z),
    Complex.real_smul]
  congr 2
  ring

private lemma norm_gaussian_charFun_term {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (t : ℝ) :
    ‖Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖ =
      Real.exp (-((l : ℝ) * C.chiSqWarden * t ^ 2 / (2 * (m : ℝ)))) := by
  have hrew : -(((l : ℝ) : ℂ) * (C.chiSqWarden : ℂ) * (t : ℂ) ^ 2 / (2 * ((m : ℝ) : ℂ))) =
      ((-((l : ℝ) * C.chiSqWarden * t ^ 2 / (2 * (m : ℝ))) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hrew, Complex.norm_exp_ofReal]

private lemma smoothing_weight_le_four (m : ℕ) (t : ℝ) :
    Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4) ≤ 4 := by
  have hexp : Real.exp (-t ^ 2 / (2 * (m : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity))
  have hden : 0 < t ^ 2 + 1 / 4 := by positivity
  calc
    Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4)
        ≤ 1 / (t ^ 2 + 1 / 4) := div_le_div_of_nonneg_right hexp hden.le
    _ ≤ 4 := by
      rw [div_le_iff₀ hden]
      linarith [sq_nonneg t]

end Prelims

/-! ### Frequency-band bounds: medium-low, contraction, and high-frequency tail -/

section FrequencyBandBounds

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- Medium-low frequency smoothed Fourier error bound: there exist positive constants $u_0$ and
$d_0$ such that for every $d \ge d_0$, the integral of $\mathcal{E}_{m,\ell}(t)$ over
$d\sqrt{\log m} < |t| \le u_0\sqrt{m}$ is $O(m^{-1})$ uniformly in $\ell / m \ge c_0 > 0$. -/
theorem proposition2_medLowFreq_bound [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ u₀ d₀ : ℝ, 0 < u₀ ∧ 0 < d₀ ∧
      ∀ {d : ℝ}, d₀ ≤ d →
        ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ m₀ : ℕ, 2 ≤ m₀ ∧
          ∀ (m l : ℕ) (hm : 0 < m), m₀ ≤ m → c₀ ≤ (l : ℝ) / (m : ℝ) →
            ∫ t in {t : ℝ | d * Real.sqrt (Real.log (m : ℝ)) < |t| ∧
                |t| ≤ u₀ * Real.sqrt (m : ℝ)},
              fourierErrDensity C m l hm t ≤ C₂ / (m : ℝ) := by
  obtain ⟨u₀, m₀, hu₀_pos, hm₀_ge2, hquad⟩ := norm_charFun_llrBlock_le_of_abs_le C
  let b : ℝ := c₀ * C.chiSqWarden / 8
  have hb_pos : 0 < b := div_pos (mul_pos hc₀ C.chiSqWarden_pos) (by norm_num)
  let d₀ : ℝ := Real.sqrt (2 / b)
  have hd₀_pos : 0 < d₀ := Real.sqrt_pos.mpr (div_pos two_pos hb_pos)
  let C₂ : ℝ := 8 * Real.sqrt (Real.pi / (b / 2))
  refine ⟨u₀, d₀, hu₀_pos, hd₀_pos, fun {d} hd ↦ ⟨C₂, by positivity, m₀, hm₀_ge2, ?_⟩⟩
  intro m l hm hm_ge hlow
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  have hd_pos : 0 < d := hd₀_pos.trans_le hd
  have hbd_ge : 1 ≤ (b / 2) * d ^ 2 := by
    have hd_sq : d₀ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hd₀_pos.le hd 2
    have hd₀_sq : d₀ ^ 2 = 2 / b := Real.sq_sqrt (div_pos two_pos hb_pos).le
    calc
      (1 : ℝ) = (b / 2) * (2 / b) := by field_simp [hb_pos.ne']
      _ = (b / 2) * d₀ ^ 2 := by rw [hd₀_sq]
      _ ≤ (b / 2) * d ^ 2 := mul_le_mul_of_nonneg_left hd_sq (by positivity)
  let band : Set ℝ :=
    {t : ℝ | d * Real.sqrt (Real.log (m : ℝ)) < |t| ∧ |t| ≤ u₀ * Real.sqrt (m : ℝ)}
  have hband_meas : MeasurableSet band :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hg_int : Integrable fun t : ℝ ↦ Real.exp (-(b / 2) * t ^ 2) :=
    integrable_exp_neg_mul_sq (half_pos hb_pos)
  have hpt : ∀ t ∈ band,
      fourierErrDensity C m l hm t ≤ (8 / (m : ℝ)) * Real.exp (-(b / 2) * t ^ 2) := by
    rintro t ⟨ht_lo, ht_hi⟩
    have hl_ge : c₀ * (m : ℝ) ≤ (l : ℝ) := (le_div_iff₀ hm_pos).mp hlow
    have hcf_llr : ‖MeasureTheory.charFun (llrSumLaw C m l hm) t‖ ≤ Real.exp (-b * t ^ 2) := by
      rw [charFun_llrSumLaw_eq_pow_sum C m l hm t, norm_pow]
      calc
        ‖∑ z : Fin m → Z,
            ((midpointBlockPMF C m hm z).toReal : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * (llrBlock C m hm z : ℂ))‖ ^ l
            ≤ (Real.exp (-(C.chiSqWarden / 8) * t ^ 2 / (m : ℝ))) ^ l :=
              pow_le_pow_left₀ (norm_nonneg _) (hquad m hm hm_ge t ht_hi) l
        _ = Real.exp (-((l : ℝ) * (C.chiSqWarden / 8) * t ^ 2 / (m : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-b * t ^ 2) := by
              rw [Real.exp_le_exp]
              have hmul : b * t ^ 2 ≤ (l : ℝ) * (C.chiSqWarden / 8) * t ^ 2 / (m : ℝ) := by
                rw [le_div_iff₀ hm_pos]
                dsimp only [b]
                calc
                  c₀ * C.chiSqWarden / 8 * t ^ 2 * (m : ℝ)
                      = (c₀ * (m : ℝ)) * ((C.chiSqWarden / 8) * t ^ 2) := by ring
                  _ ≤ (l : ℝ) * ((C.chiSqWarden / 8) * t ^ 2) :=
                        mul_le_mul_of_nonneg_right hl_ge (mul_nonneg
                          (div_nonneg C.chiSqWarden_pos.le (by norm_num)) (sq_nonneg t))
                  _ = (l : ℝ) * (C.chiSqWarden / 8) * t ^ 2 := by ring
              linarith
    have hcf_gauss :
        ‖Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖ ≤
          Real.exp (-b * t ^ 2) := by
      rw [norm_gaussian_charFun_term, Real.exp_le_exp]
      have hmul : b * t ^ 2 ≤ (l : ℝ) * C.chiSqWarden * t ^ 2 / (2 * (m : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        dsimp only [b]
        have h82 : c₀ * C.chiSqWarden / 8 ≤ c₀ * C.chiSqWarden / 2 := by
          have := mul_pos hc₀ C.chiSqWarden_pos
          linarith
        calc
          c₀ * C.chiSqWarden / 8 * t ^ 2 * (2 * (m : ℝ))
              ≤ c₀ * C.chiSqWarden / 2 * t ^ 2 * (2 * (m : ℝ)) := by gcongr
          _ = (c₀ * (m : ℝ)) * (C.chiSqWarden * t ^ 2) := by ring
          _ ≤ (l : ℝ) * (C.chiSqWarden * t ^ 2) :=
                mul_le_mul_of_nonneg_right hl_ge
                  (mul_nonneg C.chiSqWarden_pos.le (sq_nonneg t))
          _ = (l : ℝ) * C.chiSqWarden * t ^ 2 := by ring
      linarith
    have hdiff :
        ‖MeasureTheory.charFun (llrSumLaw C m l hm) t -
            Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖ ≤
          2 * Real.exp (-b * t ^ 2) :=
      (norm_sub_le _ _).trans (by linarith)
    have ht_sq : d ^ 2 * Real.log (m : ℝ) ≤ t ^ 2 := by
      have h1 : (d * Real.sqrt (Real.log (m : ℝ))) ^ 2 ≤ |t| ^ 2 :=
        pow_le_pow_left₀ (by positivity) ht_lo.le 2
      rwa [mul_pow, Real.sq_sqrt hlogm_nn, sq_abs] at h1
    have hlog_le_bt : Real.log (m : ℝ) ≤ (b / 2) * t ^ 2 := by
      calc
        Real.log (m : ℝ) ≤ ((b / 2) * d ^ 2) * Real.log (m : ℝ) :=
          le_mul_of_one_le_left hlogm_nn hbd_ge
        _ = (b / 2) * (d ^ 2 * Real.log (m : ℝ)) := by ring
        _ ≤ (b / 2) * t ^ 2 := mul_le_mul_of_nonneg_left ht_sq (by positivity)
    have hexp_split : Real.exp (-b * t ^ 2) ≤ (m : ℝ)⁻¹ * Real.exp (-(b / 2) * t ^ 2) := by
      have hexp_inv : Real.exp (-Real.log (m : ℝ)) = (m : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hm_pos]
      rw [← hexp_inv, ← Real.exp_add, Real.exp_le_exp]
      linarith
    rw [fourierErrDensity_def]
    calc
      Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4) *
          ‖MeasureTheory.charFun (llrSumLaw C m l hm) t -
            Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖
          ≤ 4 * (2 * Real.exp (-b * t ^ 2)) :=
            mul_le_mul (smoothing_weight_le_four m t) hdiff (norm_nonneg _) (by norm_num)
      _ = 8 * Real.exp (-b * t ^ 2) := by ring
      _ ≤ 8 * ((m : ℝ)⁻¹ * Real.exp (-(b / 2) * t ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_split (by norm_num)
      _ = (8 / (m : ℝ)) * Real.exp (-(b / 2) * t ^ 2) := by ring
  calc
    ∫ t in band, fourierErrDensity C m l hm t
        ≤ ∫ t in band, (8 / (m : ℝ)) * Real.exp (-(b / 2) * t ^ 2) :=
          setIntegral_mono_on (integrableOn_fourierErrDensity_band C m l hm band)
            (hg_int.const_mul _).integrableOn hband_meas hpt
    _ ≤ ∫ t : ℝ, (8 / (m : ℝ)) * Real.exp (-(b / 2) * t ^ 2) :=
          setIntegral_le_integral (hg_int.const_mul _)
            (.of_forall fun t ↦ by positivity)
    _ = (8 / (m : ℝ)) * ∫ t : ℝ, Real.exp (-(b / 2) * t ^ 2) := integral_const_mul _ _
    _ = C₂ / (m : ℝ) := by
          rw [integral_gaussian (b / 2)]
          dsimp only [C₂]
          ring

/-- Uniform contraction band bound: for every cutoff $u_0 > 0$ and every $k > 0$, there exist
constants $c_3 > 0$, $C_3 \ge 0$, and $m_0 \ge 2$ such that the integral of
$\mathcal{E}_{m,\ell}(t)$ over $u_0\sqrt{m} < |t| \le \sqrt{k m \log m}$ is at most
$C_3 e^{-c_3 m}$ uniformly in $\ell / m \ge c_0 > 0$. -/
theorem proposition3_contraction_bound [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) {c₀ u₀ k : ℝ}
    (hc₀ : 0 < c₀) (hu₀ : 0 < u₀) (hk : 0 < k) :
    ∃ c₃ C₃ : ℝ, 0 < c₃ ∧ 0 ≤ C₃ ∧ ∃ m₀ : ℕ, 2 ≤ m₀ ∧
      ∀ (m l : ℕ) (hm : 0 < m), m₀ ≤ m → c₀ ≤ (l : ℝ) / (m : ℝ) →
        ∫ t in {t : ℝ | u₀ * Real.sqrt (m : ℝ) < |t| ∧
            |t| ≤ Real.sqrt (k * (m : ℝ) * Real.log (m : ℝ))},
          fourierErrDensity C m l hm t ≤ C₃ * Real.exp (-c₃ * (m : ℝ)) := by
  obtain ⟨η, m₀, hη_mem, hm₀_ge2, hcontr⟩ := norm_charFun_llrBlock_contraction C hu₀ hk
  rcases hη_mem with ⟨hη_pos, hη_lt1⟩
  have hlogη_neg : Real.log η < 0 := Real.log_neg hη_pos hη_lt1
  let c_D7 : ℝ := -c₀ * Real.log η
  have hc_D7_pos : 0 < c_D7 := by dsimp only [c_D7]; nlinarith
  let c_D8 : ℝ := c₀ * C.chiSqWarden * u₀ ^ 2 / 2
  have hc_D8_pos : 0 < c_D8 :=
    div_pos (mul_pos (mul_pos hc₀ C.chiSqWarden_pos) (sq_pos_of_pos hu₀)) two_pos
  let c_D9 : ℝ := min c_D7 c_D8
  have hc_D9_pos : 0 < c_D9 := lt_min hc_D7_pos hc_D8_pos
  let c₃ : ℝ := c_D9 / 2
  have hc₃_pos : 0 < c₃ := half_pos hc_D9_pos
  let C₃ : ℝ := 16 * Real.sqrt k / c₃
  refine ⟨c₃, C₃, hc₃_pos, by positivity, m₀, hm₀_ge2, fun m l hm hm_ge hlow ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  set R : ℝ := Real.sqrt (k * (m : ℝ) * Real.log (m : ℝ))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  let band : Set ℝ := {t : ℝ | u₀ * Real.sqrt (m : ℝ) < |t| ∧ |t| ≤ R}
  have hband_meas : MeasurableSet band :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hband_sub : band ⊆ Icc (-R) R := fun t ht ↦ abs_le.mp ht.2
  have hband_fin : volume band < ∞ :=
    measure_lt_top_of_subset hband_sub measure_Icc_lt_top.ne
  have hl_ge : c₀ * (m : ℝ) ≤ (l : ℝ) := (le_div_iff₀ hm_pos).mp hlow
  have hpt : ∀ t ∈ band, fourierErrDensity C m l hm t ≤ 8 * Real.exp (-c_D9 * (m : ℝ)) := by
    rintro t ⟨ht_lo, ht_hi⟩
    have hcf_llr :
        ‖MeasureTheory.charFun (llrSumLaw C m l hm) t‖ ≤ Real.exp (-c_D9 * (m : ℝ)) := by
      rw [charFun_llrSumLaw_eq_pow_sum C m l hm t, norm_pow]
      have h1 :
          ‖∑ z : Fin m → Z,
              ((midpointBlockPMF C m hm z).toReal : ℂ) *
                Complex.exp (Complex.I * (t : ℂ) * (llrBlock C m hm z : ℂ))‖ ^ l ≤ η ^ l :=
        pow_le_pow_left₀ (norm_nonneg _) (hcontr m hm hm_ge t ht_lo.le ht_hi) l
      have h2 : η ^ l = Real.exp ((l : ℝ) * Real.log η) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hη_pos, mul_comm]
      have h3 : (l : ℝ) * Real.log η ≤ -c_D9 * (m : ℝ) := by
        have hc9_le : c_D9 ≤ c_D7 := min_le_left _ _
        have hl_log : (l : ℝ) * Real.log η ≤ (c₀ * (m : ℝ)) * Real.log η :=
          mul_le_mul_of_nonpos_right hl_ge hlogη_neg.le
        dsimp only [c_D7] at hc9_le
        nlinarith
      exact h1.trans (h2.trans_le (Real.exp_le_exp.mpr h3))
    have hcf_gauss :
        ‖Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖ ≤
          Real.exp (-c_D9 * (m : ℝ)) := by
      rw [norm_gaussian_charFun_term, Real.exp_le_exp]
      have ht2 : u₀ ^ 2 * (m : ℝ) ≤ t ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) ht_lo.le 2
        rwa [mul_pow, Real.sq_sqrt hm_pos.le, sq_abs] at hsq
      have hc9_le : c_D9 ≤ c_D8 := min_le_right _ _
      have hχ : 0 < C.chiSqWarden := C.chiSqWarden_pos
      have hmul : c_D8 * (m : ℝ) ≤ (l : ℝ) * C.chiSqWarden * t ^ 2 / (2 * (m : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        dsimp only [c_D8]
        calc
          c₀ * C.chiSqWarden * u₀ ^ 2 / 2 * (m : ℝ) * (2 * (m : ℝ))
              = (c₀ * (m : ℝ)) * C.chiSqWarden * (u₀ ^ 2 * (m : ℝ)) := by ring
          _ ≤ (l : ℝ) * C.chiSqWarden * t ^ 2 := by
                have h1 : c₀ * (m : ℝ) * C.chiSqWarden ≤ (l : ℝ) * C.chiSqWarden :=
                  mul_le_mul_of_nonneg_right hl_ge hχ.le
                exact mul_le_mul h1 ht2 (by positivity) (by positivity)
      have hc9_mul : c_D9 * (m : ℝ) ≤ c_D8 * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hc9_le hm_pos.le
      linarith
    have hdiff :
        ‖MeasureTheory.charFun (llrSumLaw C m l hm) t -
            Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖ ≤
          2 * Real.exp (-c_D9 * (m : ℝ)) :=
      (norm_sub_le _ _).trans (by linarith)
    rw [fourierErrDensity_def]
    calc
      Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4) *
          ‖MeasureTheory.charFun (llrSumLaw C m l hm) t -
            Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖
          ≤ 4 * (2 * Real.exp (-c_D9 * (m : ℝ))) :=
            mul_le_mul (smoothing_weight_le_four m t) hdiff (norm_nonneg _) (by norm_num)
      _ = 8 * Real.exp (-c_D9 * (m : ℝ)) := by ring
  have hvol_le : volume.real band ≤ 2 * R := by
    calc
      volume.real band ≤ volume.real (Icc (-R) R) :=
        measureReal_mono hband_sub measure_Icc_lt_top.ne
      _ = 2 * R := by
        rw [Real.volume_real_Icc, sub_neg_eq_add, ← two_mul, max_eq_left (by positivity)]
  have hR_le : R ≤ Real.sqrt k * (m : ℝ) := by
    have hlog_le_m : Real.log (m : ℝ) ≤ (m : ℝ) := Real.log_le_self hm_pos.le
    calc
      R ≤ Real.sqrt (k * (m : ℝ) * (m : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le_m (by positivity))
      _ = Real.sqrt (k * (m : ℝ) ^ 2) := by congr 1; ring
      _ = Real.sqrt k * (m : ℝ) := by rw [Real.sqrt_mul hk.le, Real.sqrt_sq hm_pos.le]
  have hm_exp : (m : ℝ) * Real.exp (-c_D9 * (m : ℝ)) ≤ (1 / c₃) * Real.exp (-c₃ * (m : ℝ)) := by
    have hlin : c₃ * (m : ℝ) ≤ Real.exp (c₃ * (m : ℝ)) := by
      linarith [Real.add_one_le_exp (c₃ * (m : ℝ))]
    have hm_le : (m : ℝ) ≤ (1 / c₃) * Real.exp (c₃ * (m : ℝ)) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hc₃_pos]
      linarith
    calc
      (m : ℝ) * Real.exp (-c_D9 * (m : ℝ))
          ≤ ((1 / c₃) * Real.exp (c₃ * (m : ℝ))) * Real.exp (-c_D9 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hm_le (Real.exp_pos _).le
      _ = (1 / c₃) * Real.exp (c₃ * (m : ℝ) + (-c_D9 * (m : ℝ))) := by
            rw [mul_assoc, ← Real.exp_add]
      _ = (1 / c₃) * Real.exp (-c₃ * (m : ℝ)) := by
            congr 2; dsimp only [c₃]; ring
  calc
    ∫ t in band, fourierErrDensity C m l hm t
        ≤ ∫ _ in band, (8 * Real.exp (-c_D9 * (m : ℝ))) :=
          setIntegral_mono_on (integrableOn_fourierErrDensity_band C m l hm band)
            (integrableOn_const hband_fin.ne) hband_meas hpt
    _ = volume.real band * (8 * Real.exp (-c_D9 * (m : ℝ))) := setIntegral_const _
    _ ≤ (2 * R) * (8 * Real.exp (-c_D9 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hvol_le (by positivity)
    _ ≤ (2 * (Real.sqrt k * (m : ℝ))) * (8 * Real.exp (-c_D9 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le two_pos.le) (by positivity)
    _ = 16 * Real.sqrt k * ((m : ℝ) * Real.exp (-c_D9 * (m : ℝ))) := by ring
    _ ≤ 16 * Real.sqrt k * ((1 / c₃) * Real.exp (-c₃ * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hm_exp (by positivity)
    _ = C₃ * Real.exp (-c₃ * (m : ℝ)) := by dsimp only [C₃]; ring

private lemma fourierErrDensity_le_two_mul_weight [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) (t : ℝ) :
    fourierErrDensity C m l hm t ≤
      2 * (Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4)) := by
  have hcf1 : ‖MeasureTheory.charFun (llrSumLaw C m l hm) t‖ ≤ 1 := norm_charFun_le_one t
  have hcf2 :
      ‖Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖ ≤ 1 := by
    rw [norm_gaussian_charFun_term, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg l)
      C.chiSqWarden_pos.le) (sq_nonneg t)) (by positivity))
  have hdiff :
      ‖MeasureTheory.charFun (llrSumLaw C m l hm) t -
          Complex.exp (-((l : ℝ) * C.chiSqWarden * (t : ℂ) ^ 2 / (2 * (m : ℝ))))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith)
  rw [fourierErrDensity_def]
  exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring)

/-- High-frequency tail smoothed Fourier error bound: for every $k \ge 1$, $m \ge 2$, and $\ell$,
the integral of $\mathcal{E}_{m,\ell}(t)$ over $|t| > \sqrt{k m \log m}$ is at most $12 / m$. -/
theorem proposition4_highFreq_bound [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) {k : ℝ} (hk : 1 ≤ k)
    (m l : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m) :
    ∫ t in {t : ℝ | Real.sqrt (k * (m : ℝ) * Real.log (m : ℝ)) < |t|},
      fourierErrDensity C m l hm t ≤ 12 / (m : ℝ) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  let band : Set ℝ := {t : ℝ | Real.sqrt (k * (m : ℝ) * Real.log (m : ℝ)) < |t|}
  have hband_meas : MeasurableSet band :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have htail_int : IntegrableOn
      (fun t : ℝ ↦ 2 * (Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4))) band :=
    (integrableOn_tail_exp_neg_sq_div_sq_add_quarter hk hm_real).const_mul 2
  calc
    ∫ t in band, fourierErrDensity C m l hm t
        ≤ ∫ t in band, 2 * (Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4)) :=
          setIntegral_mono_on (integrableOn_fourierErrDensity_band C m l hm band) htail_int
            hband_meas fun t _ ↦ fourierErrDensity_le_two_mul_weight C m l hm t
    _ = 2 * ∫ t in band, Real.exp (-t ^ 2 / (2 * (m : ℝ))) / (t ^ 2 + 1 / 4) :=
          integral_const_mul _ _
    _ ≤ 2 * (6 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (integral_tail_exp_neg_sq_div_sq_add_quarter_le hk hm_real) two_pos.le
    _ = 12 / (m : ℝ) := by ring

end FrequencyBandBounds

/-! ### Four-band decomposition, total smoothed Fourier error, and Laplace-kernel approximation -/

section SmoothedAndDesmoothedError

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

private lemma setIntegral_abs_le_split {f : ℝ → ℝ} (hf : Integrable f) {p q : ℝ} (hpq : p ≤ q) :
    ∫ t in {t : ℝ | |t| ≤ q}, f t =
      (∫ t in {t : ℝ | |t| ≤ p}, f t) + ∫ t in {t : ℝ | p < |t| ∧ |t| ≤ q}, f t := by
  let A : Set ℝ := {t : ℝ | |t| ≤ p}
  let B : Set ℝ := {t : ℝ | p < |t| ∧ |t| ≤ q}
  have hB_meas : MeasurableSet B :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun t hA hB ↦ not_lt_of_ge hA hB.1
  have hunion : {t : ℝ | |t| ≤ q} = A ∪ B := by
    ext t
    simp only [A, B, mem_ofPred_eq, mem_union]
    exact ⟨fun ht ↦ (le_or_gt |t| p).imp id (fun hgt ↦ ⟨hgt, ht⟩),
      fun h ↦ h.elim (fun h1 ↦ h1.trans hpq) And.right⟩
  rw [hunion, setIntegral_union hdisj hB_meas hf.integrableOn hf.integrableOn]

private lemma integral_fourierErrDensity_four_band [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ t : ℝ, fourierErrDensity C m l hm t =
      (∫ t in {t : ℝ | |t| ≤ a}, fourierErrDensity C m l hm t) +
        (∫ t in {t : ℝ | a < |t| ∧ |t| ≤ b}, fourierErrDensity C m l hm t) +
        (∫ t in {t : ℝ | b < |t| ∧ |t| ≤ c}, fourierErrDensity C m l hm t) +
        (∫ t in {t : ℝ | c < |t|}, fourierErrDensity C m l hm t) := by
  have hf : Integrable (fourierErrDensity C m l hm) := integrable_fourierErrDensity C m l hm
  let A : Set ℝ := {t : ℝ | |t| ≤ c}
  let B : Set ℝ := {t : ℝ | c < |t|}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const continuous_abs.measurable
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun _ hA hB ↦ not_lt_of_ge (mem_ofPred_eq.mp hA) (mem_ofPred_eq.mp hB)
  have huniv : (Set.univ : Set ℝ) = A ∪ B := by
    ext t
    simp only [A, B, mem_univ, mem_union, mem_ofPred_eq, true_iff]
    exact le_or_gt |t| c
  rw [← setIntegral_univ, huniv, setIntegral_union hdisj hB_meas hf.integrableOn hf.integrableOn,
    setIntegral_abs_le_split hf hbc, setIntegral_abs_le_split hf hab]

private lemma integral_fourierErrDensity_le_four_pi [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) :
    ∫ t : ℝ, fourierErrDensity C m l hm t ≤ 4 * Real.pi := by
  have hpt : ∀ t : ℝ, fourierErrDensity C m l hm t ≤ 2 * (1 / (t ^ 2 + 1 / 4)) := fun t ↦ by
    have hexp : Real.exp (-t ^ 2 / (2 * (m : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity))
    exact (fourierErrDensity_le_two_mul_weight C m l hm t).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp (by positivity)) two_pos.le)
  calc
    ∫ t : ℝ, fourierErrDensity C m l hm t
        ≤ ∫ t : ℝ, 2 * (1 / (t ^ 2 + 1 / 4)) :=
          integral_mono (integrable_fourierErrDensity C m l hm)
            (integrable_inv_sq_add_quarter.const_mul 2) hpt
    _ = 2 * ∫ t : ℝ, 1 / (t ^ 2 + 1 / 4) := integral_const_mul _ _
    _ = 4 * Real.pi := by rw [integral_inv_sq_add_quarter]; ring

private lemma log_div_nat_le_four_div_sqrt {m : ℕ} (hm : 0 < m) :
    Real.log (m : ℝ) / (m : ℝ) ≤ 4 / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set r : ℝ := Real.sqrt (Real.sqrt (m : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hm_pos)
  have hr_ge1 : 1 ≤ r :=
    Real.le_sqrt_of_sq_le (by rw [one_pow]; exact Real.le_sqrt_of_sq_le (by rwa [one_pow]))
  have hr2 : r ^ 2 = Real.sqrt (m : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = (m : ℝ) := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (m : ℝ) := by rw [hr2, Real.sq_sqrt hm_pos.le]
  have hlog_le : Real.log (m : ℝ) ≤ 4 * r := by
    rw [← hr4, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_self hr_pos.le]
  have hr23 : r ^ 2 ≤ r ^ 3 :=
    (le_mul_of_one_le_right (sq_nonneg r) hr_ge1).trans_eq (by ring)
  calc
    Real.log (m : ℝ) / (m : ℝ) ≤ (4 * r) / (m : ℝ) :=
      div_le_div_of_nonneg_right hlog_le hm_pos.le
    _ = (4 * r) / r ^ 4 := by rw [hr4]
    _ = 4 / r ^ 3 := by field_simp [hr_pos.ne']
    _ ≤ 4 / r ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hr23
    _ = 4 / Real.sqrt (m : ℝ) := by rw [hr2]

/-- Total smoothed Fourier error bound: for $0 < c_0 \le c_1$, there exists $C_S \ge 0$ such that
$|\mathbb{E}[h(L_{m,\ell} + G_m)] - \mathbb{E}[h(N_{m,\ell} + G_m)]| \le C_S / m$ for all
$m \ge 1$ and $c_0 \le \ell / m \le c_1$. -/
theorem smoothed_fourier_error_le [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) :
    ∃ C_S : ℝ, 0 ≤ C_S ∧
      ∀ (m l : ℕ) (hm : 0 < m),
        c₀ ≤ (l : ℝ) / (m : ℝ) → (l : ℝ) / (m : ℝ) ≤ c₁ →
          |∫ x : ℝ, laplaceKernel x
                ∂((llrSumLaw C m l hm) ∗ ProbabilityTheory.gaussianReal 0 (1 / (m : ℝ≥0))) -
              ∫ x : ℝ, laplaceKernel x
                ∂((ProbabilityTheory.gaussianReal 0
                    ⟨(l : ℝ) * C.chiSqWarden / (m : ℝ),
                      by have := C.chiSqWarden_pos; positivity⟩) ∗
                  ProbabilityTheory.gaussianReal 0 (1 / (m : ℝ≥0)))| ≤
            C_S / (m : ℝ) := by
  obtain ⟨u₀, d₀, hu₀_pos, hd₀_pos, hprop2_all⟩ := proposition2_medLowFreq_bound C hc₀
  obtain ⟨C₂, hC₂_nn, m₀_2, hm₀_2_ge2, hprop2⟩ := hprop2_all le_rfl
  obtain ⟨C₁, hC₁_nn, m₀_1, _, hprop1⟩ := proposition1_lowFreq_bound C hc₀ hc₀₁ hd₀_pos
  let k : ℝ := max 1 (2 * u₀ ^ 2)
  have hk_ge1 : 1 ≤ k := le_max_left _ _
  have hk_pos : 0 < k := zero_lt_one.trans_le hk_ge1
  obtain ⟨c₃, C₃, hc₃_pos, hC₃_nn, m₀_3, _, hprop3⟩ :=
    proposition3_contraction_bound C hc₀ hu₀_pos hk_pos
  let m_split : ℕ := max 3 (Nat.ceil ((4 * d₀ ^ 2 / u₀ ^ 2) ^ 2))
  let M₀ : ℕ := max (max m₀_1 m₀_2) (max m₀_3 m_split)
  have hM₀_ge3 : 3 ≤ M₀ :=
    (le_max_left 3 _).trans ((le_max_right m₀_3 _).trans (le_max_right _ _))
  let C_large : ℝ := (1 / (2 * Real.pi)) * (C₁ + C₂ + C₃ / c₃ + 12)
  let C_S : ℝ := max C_large (2 * (M₀ : ℝ))
  refine ⟨C_S, le_trans (by positivity) (le_max_left _ _), fun m l hm hlow hhigh ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hm_lt : m < M₀
  · have hm_le_M₀ : (m : ℝ) ≤ (M₀ : ℝ) := Nat.cast_le.mpr hm_lt.le
    have h2 : (2 : ℝ) ≤ (2 * (M₀ : ℝ)) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      linarith
    calc
      |∫ x : ℝ, laplaceKernel x
            ∂((llrSumLaw C m l hm) ∗ ProbabilityTheory.gaussianReal 0 (1 / (m : ℝ≥0))) -
          ∫ x : ℝ, laplaceKernel x
            ∂((ProbabilityTheory.gaussianReal 0
                ⟨(l : ℝ) * C.chiSqWarden / (m : ℝ),
                  by have := C.chiSqWarden_pos; positivity⟩) ∗
              ProbabilityTheory.gaussianReal 0 (1 / (m : ℝ≥0)))|
          ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, fourierErrDensity C m l hm t :=
            abs_integral_laplaceKernel_llrSumLaw_conv_sub_le_charFun C m l hm
      _ ≤ (1 / (2 * Real.pi)) * (4 * Real.pi) :=
            mul_le_mul_of_nonneg_left (integral_fourierErrDensity_le_four_pi C m l hm)
              (by positivity)
      _ = 2 := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ (2 * (M₀ : ℝ)) / (m : ℝ) := h2
      _ ≤ C_S / (m : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hm_pos.le
  · push Not at hm_lt
    have hm1 : m₀_1 ≤ m := ((le_max_left m₀_1 m₀_2).trans (le_max_left _ _)).trans hm_lt
    have hm2 : m₀_2 ≤ m := ((le_max_right m₀_1 m₀_2).trans (le_max_left _ _)).trans hm_lt
    have hm3 : m₀_3 ≤ m := ((le_max_left m₀_3 m_split).trans (le_max_right _ _)).trans hm_lt
    have hms : m_split ≤ m := ((le_max_right m₀_3 m_split).trans (le_max_right _ _)).trans hm_lt
    have hm_ge3 : 3 ≤ m := hM₀_ge3.trans hm_lt
    have hm_ge2 : 2 ≤ m := by omega
    have hlog3 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
    have hlogm_gt1 : 1 < Real.log (m : ℝ) :=
      hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hm_ge3))
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := (zero_lt_one.trans hlogm_gt1).le
    set a : ℝ := d₀ * Real.sqrt (Real.log (m : ℝ))
    set b : ℝ := u₀ * Real.sqrt (m : ℝ)
    set c : ℝ := Real.sqrt (k * (m : ℝ) * Real.log (m : ℝ))
    have hab : a ≤ b := by
      have hm_ceil : ((4 * d₀ ^ 2 / u₀ ^ 2) ^ 2 : ℝ) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 3 _).trans hms))
      have hsqrt_ge : 4 * d₀ ^ 2 / u₀ ^ 2 ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le hm_ceil
      have hdiv_le : Real.log (m : ℝ) / (m : ℝ) ≤ u₀ ^ 2 / d₀ ^ 2 := by
        have hu₀2_pos : 0 < u₀ ^ 2 := sq_pos_of_pos hu₀_pos
        have hd₀2_pos : 0 < d₀ ^ 2 := sq_pos_of_pos hd₀_pos
        have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
        have h4 : 4 / Real.sqrt (m : ℝ) ≤ u₀ ^ 2 / d₀ ^ 2 := by
          rw [div_le_div_iff₀ hsqrt_pos hd₀2_pos]
          have := (div_le_iff₀ hu₀2_pos).mp hsqrt_ge
          linarith
        exact (log_div_nat_le_four_div_sqrt hm).trans h4
      have ha2_le_b2 : a ^ 2 ≤ b ^ 2 := by
        have ha2 : a ^ 2 = d₀ ^ 2 * Real.log (m : ℝ) := by
          dsimp only [a]; rw [mul_pow, Real.sq_sqrt hlogm_nn]
        have hb2 : b ^ 2 = u₀ ^ 2 * (m : ℝ) := by
          dsimp only [b]; rw [mul_pow, Real.sq_sqrt hm_pos.le]
        rw [ha2, hb2]
        have hmul := (div_le_div_iff₀ hm_pos (sq_pos_of_pos hd₀_pos)).mp hdiv_le
        linarith
      exact le_of_sq_le_sq ha2_le_b2 (by positivity)
    have hbc : b ≤ c := by
      have hb2_le_c2 : b ^ 2 ≤ c ^ 2 := by
        have hb2 : b ^ 2 = u₀ ^ 2 * (m : ℝ) := by
          dsimp only [b]; rw [mul_pow, Real.sq_sqrt hm_pos.le]
        have hc2 : c ^ 2 = k * (m : ℝ) * Real.log (m : ℝ) :=
          Real.sq_sqrt (mul_nonneg (mul_nonneg hk_pos.le hm_pos.le) hlogm_nn)
        have hu2_le_k : u₀ ^ 2 ≤ k := by
          have : 2 * u₀ ^ 2 ≤ k := le_max_right 1 _
          nlinarith [sq_nonneg u₀]
        rw [hb2, hc2]
        calc
          u₀ ^ 2 * (m : ℝ) ≤ k * (m : ℝ) := mul_le_mul_of_nonneg_right hu2_le_k hm_pos.le
          _ ≤ k * (m : ℝ) * Real.log (m : ℝ) :=
                le_mul_of_one_le_right (by positivity) hlogm_gt1.le
      exact le_of_sq_le_sq hb2_le_c2 (by positivity)
    have hband3_inv : C₃ * Real.exp (-c₃ * (m : ℝ)) ≤ (C₃ / c₃) / (m : ℝ) := by
      have hlin : c₃ * (m : ℝ) ≤ Real.exp (c₃ * (m : ℝ)) := by
        linarith [Real.add_one_le_exp (c₃ * (m : ℝ))]
      have hexp_inv : Real.exp (-c₃ * (m : ℝ)) ≤ 1 / (c₃ * (m : ℝ)) := by
        rw [show -c₃ * (m : ℝ) = -(c₃ * (m : ℝ)) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ (mul_pos hc₃_pos hm_pos) hlin
      calc
        C₃ * Real.exp (-c₃ * (m : ℝ)) ≤ C₃ * (1 / (c₃ * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_inv hC₃_nn
        _ = (C₃ / c₃) / (m : ℝ) := by ring
    have htotal_int :
        ∫ t : ℝ, fourierErrDensity C m l hm t ≤ (C₁ + C₂ + C₃ / c₃ + 12) / (m : ℝ) := by
      rw [integral_fourierErrDensity_four_band C m l hm hab hbc]
      have h1 := hprop1 m l hm hm1 hlow hhigh
      have h2 := hprop2 m l hm hm2 hlow
      have h3 := (hprop3 m l hm hm3 hlow).trans hband3_inv
      have h4 := proposition4_highFreq_bound C hk_ge1 m l hm hm_ge2
      calc
        (∫ t in {t : ℝ | |t| ≤ a}, fourierErrDensity C m l hm t) +
            (∫ t in {t : ℝ | a < |t| ∧ |t| ≤ b}, fourierErrDensity C m l hm t) +
            (∫ t in {t : ℝ | b < |t| ∧ |t| ≤ c}, fourierErrDensity C m l hm t) +
            (∫ t in {t : ℝ | c < |t|}, fourierErrDensity C m l hm t)
            ≤ C₁ / (m : ℝ) + C₂ / (m : ℝ) + (C₃ / c₃) / (m : ℝ) + 12 / (m : ℝ) :=
              add_le_add (add_le_add (add_le_add h1 h2) h3) h4
        _ = (C₁ + C₂ + C₃ / c₃ + 12) / (m : ℝ) := by ring
    calc
      |∫ x : ℝ, laplaceKernel x
            ∂((llrSumLaw C m l hm) ∗ ProbabilityTheory.gaussianReal 0 (1 / (m : ℝ≥0))) -
          ∫ x : ℝ, laplaceKernel x
            ∂((ProbabilityTheory.gaussianReal 0
                ⟨(l : ℝ) * C.chiSqWarden / (m : ℝ),
                  by have := C.chiSqWarden_pos; positivity⟩) ∗
              ProbabilityTheory.gaussianReal 0 (1 / (m : ℝ≥0)))|
          ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, fourierErrDensity C m l hm t :=
            abs_integral_laplaceKernel_llrSumLaw_conv_sub_le_charFun C m l hm
      _ ≤ (1 / (2 * Real.pi)) * ((C₁ + C₂ + C₃ / c₃ + 12) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left htotal_int (by positivity)
      _ = C_large / (m : ℝ) := by dsimp only [C_large]; ring
      _ ≤ C_S / (m : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) hm_pos.le

/-- Desmoothed Laplace-kernel expectation approximation: for $0 < c_0 \le c_1$, there exists
$C_B \ge 0$ such that $|\mathbb{E}[h(L_{m,\ell})] - \mathbb{E}[h(N_{m,\ell})]| \le C_B / m$ for
all $m \ge 1$ and $c_0 \le \ell / m \le c_1$. -/
theorem llrSum_laplaceKernel_approx [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧
      ∀ (m l : ℕ) (hm : 0 < m),
        c₀ ≤ (l : ℝ) / (m : ℝ) → (l : ℝ) / (m : ℝ) ≤ c₁ →
          |∫ x : ℝ, laplaceKernel x ∂(llrSumLaw C m l hm) -
              ∫ x : ℝ, laplaceKernel x
                ∂(ProbabilityTheory.gaussianReal 0
                  ⟨(l : ℝ) * C.chiSqWarden / (m : ℝ),
                    by have := C.chiSqWarden_pos; positivity⟩)| ≤
            C_B / (m : ℝ) := by
  obtain ⟨C_S, hC_S_nn, hS⟩ := smoothed_fourier_error_le C hc₀ hc₀₁
  obtain ⟨C_5L, hC_5L_nn, h5L⟩ := desmoothing_llrSum_le C hc₀ hc₀₁
  let C_5N : ℝ := 1 + 2 / Real.sqrt (2 * Real.pi * (c₀ * C.chiSqWarden))
  have hC_5N_nn : 0 ≤ C_5N := by
    have := mul_pos hc₀ C.chiSqWarden_pos
    positivity
  let C_B : ℝ := C_5L + C_S + C_5N
  refine ⟨C_B, by positivity, fun m l hm hlow hhigh ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hl_pos_real : 0 < (l : ℝ) :=
    lt_of_lt_of_le (mul_pos hc₀ hm_pos) ((le_div_iff₀ hm_pos).mp hlow)
  have hl : 0 < l := Nat.cast_pos.mp hl_pos_real
  let v : ℝ≥0 := ⟨(l : ℝ) * C.chiSqWarden / (m : ℝ), by have := C.chiSqWarden_pos; positivity⟩
  let G : Measure ℝ := ProbabilityTheory.gaussianReal 0 (1 / (m : ℝ≥0))
  have hv_eq : (((l : ℝ) * C.chiSqWarden / (m : ℝ) : ℝ).toNNReal) = v :=
    Subtype.ext (Real.coe_toNNReal _ v.2)
  have hdesm_L :
      |∫ x : ℝ, laplaceKernel x ∂(llrSumLaw C m l hm) -
          ∫ x : ℝ, laplaceKernel x ∂((llrSumLaw C m l hm) ∗ G)| ≤ C_5L / (m : ℝ) := by
    rw [abs_sub_comm]
    exact h5L m l hm hl hlow hhigh
  have hsm :
      |∫ x : ℝ, laplaceKernel x ∂((llrSumLaw C m l hm) ∗ G) -
          ∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v ∗ G)| ≤
        C_S / (m : ℝ) :=
    hS m l hm hlow hhigh
  have hdesm_N :
      |∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v ∗ G) -
          ∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v)| ≤ C_5N / (m : ℝ) := by
    have h := desmoothing_gaussian_le C hc₀ hm hl hlow
    dsimp only at h
    rwa [hv_eq] at h
  calc
    |∫ x : ℝ, laplaceKernel x ∂(llrSumLaw C m l hm) -
        ∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v)|
        ≤ |∫ x : ℝ, laplaceKernel x ∂(llrSumLaw C m l hm) -
              ∫ x : ℝ, laplaceKernel x ∂((llrSumLaw C m l hm) ∗ G)| +
            |∫ x : ℝ, laplaceKernel x ∂((llrSumLaw C m l hm) ∗ G) -
              ∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v ∗ G)| +
            |∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v ∗ G) -
              ∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v)| := by
          linarith [abs_sub_le
            (∫ x : ℝ, laplaceKernel x ∂(llrSumLaw C m l hm))
            (∫ x : ℝ, laplaceKernel x ∂((llrSumLaw C m l hm) ∗ G))
            (∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v)),
            abs_sub_le
            (∫ x : ℝ, laplaceKernel x ∂((llrSumLaw C m l hm) ∗ G))
            (∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v ∗ G))
            (∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v))]
    _ ≤ C_5L / (m : ℝ) + C_S / (m : ℝ) + C_5N / (m : ℝ) :=
          add_le_add (add_le_add hdesm_L hsm) hdesm_N
    _ = C_B / (m : ℝ) := by dsimp only [C_B]; ring

end SmoothedAndDesmoothedError

/-! ### Variational distance approximation for PPM -/

section PPMVariationalApproximation

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- Blockwise Gaussian $Q$-function approximation for the variational distance between
$P_m^{\otimes \ell}$ and $(Q_0^{\otimes m})^{\otimes \ell}$ with $O(m^{-1})$ uniform error across
$c_0 \le \ell / m \le c_1$. -/
theorem ppmBlockProd_tv_approx
    (C : BinaryCovertDMC Y Z) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) :
    ∃ C_blk : ℝ, 0 ≤ C_blk ∧
      ∀ (m l : ℕ) (hm : 0 < m),
        c₀ ≤ (l : ℝ) / (m : ℝ) → (l : ℝ) / (m : ℝ) ≤ c₁ →
          |tvPMF (ppmBlockProdPMF C.Q₀ C.Q₁ m l hm)
              (constProdPMF (constProdPMF C.Q₀ m) l) -
            (1 - 2 * gaussianQ
              ((1 / 2 : ℝ) * Real.sqrt ((l : ℝ) * C.chiSqWarden / (m : ℝ))))| ≤
            C_blk / (m : ℝ) := by
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  obtain ⟨m₀_A, C_A, hm₀_A_pos, hC_A_nn, hA⟩ := bhattacharyyaBlock_pow_approx C
  obtain ⟨C_B, hC_B_nn, hB⟩ := llrSum_laplaceKernel_approx C hc₀ hc₀₁
  have hχ : 0 < C.chiSqWarden := C.chiSqWarden_pos
  have hc₁_pos : 0 < c₁ := hc₀.trans_le hc₀₁
  let C_A_all : ℝ := max (C_A * c₁) (m₀_A : ℝ)
  let C_blk : ℝ := C_A_all + C_B
  refine ⟨C_blk, by positivity, fun m l hm hlow hhigh ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hl_pos : 0 < (l : ℝ) :=
    lt_of_lt_of_le (mul_pos hc₀ hm_pos) ((le_div_iff₀ hm_pos).mp hlow)
  set ρ_l : ℝ := (bhattacharyyaBlock C m hm) ^ l
  set E_rho : ℝ := Real.exp (-((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ)))
  set I_L : ℝ := ∫ x : ℝ, laplaceKernel x ∂(llrSumLaw C m l hm)
  let v : ℝ≥0 := ⟨(l : ℝ) * C.chiSqWarden / (m : ℝ), by positivity⟩
  have hv_pos : 0 < (v : ℝ) := div_pos (mul_pos hl_pos hχ) hm_pos
  set I_N : ℝ := ∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v)
  have hmid :
      1 - tvPMF (ppmBlockProdPMF C.Q₀ C.Q₁ m l hm) (constProdPMF (constProdPMF C.Q₀ m) l) =
        ρ_l * I_L := by
    rw [tvPMF_ppmBlockProdPMF_midpoint C m l hm, ← integral_laplaceKernel_llrSumLaw C m l hm]
  have hgauss_cancel :
      E_rho * I_N =
        2 * gaussianQ ((1 / 2 : ℝ) * Real.sqrt ((l : ℝ) * C.chiSqWarden / (m : ℝ))) := by
    dsimp only [I_N, E_rho]
    rw [integral_laplaceKernel_gaussianReal v hv_pos]
    have hexp_one :
        Real.exp (-((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ))) * Real.exp ((v : ℝ) / 8) = 1 := by
      rw [← Real.exp_add, show -((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ)) + (v : ℝ) / 8 = 0 by
        change -((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ)) +
          ((l : ℝ) * C.chiSqWarden / (m : ℝ)) / 8 = 0; ring, Real.exp_zero]
    have hmul : E_rho * (2 * Real.exp ((v : ℝ) / 8) * gaussianQ (Real.sqrt (v : ℝ) / 2)) =
        2 * (E_rho * Real.exp ((v : ℝ) / 8)) * gaussianQ (Real.sqrt (v : ℝ) / 2) := by ring
    dsimp only [E_rho] at hmul
    rw [hmul, hexp_one, mul_one]
    congr 2
    change Real.sqrt ((l : ℝ) * C.chiSqWarden / (m : ℝ)) / 2 = _
    ring
  have hE_le1 : E_rho ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  have hρ_bound : |ρ_l - E_rho| ≤ C_A_all / (m : ℝ) := by
    by_cases hm_lt : m < m₀_A
    · have hρ0 : 0 ≤ ρ_l := pow_nonneg (bhattacharyyaBlock_nonneg C m hm) l
      have hρ1 : ρ_l ≤ 1 := pow_le_one₀ (bhattacharyyaBlock_nonneg C m hm)
        (bhattacharyyaBlock_le_one C m hm)
      have hE0 : 0 ≤ E_rho := (Real.exp_pos _).le
      have habs1 : |ρ_l - E_rho| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (habs1.trans ((one_le_div hm_pos).mpr (Nat.cast_le.mpr hm_lt.le))).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) hm_pos.le)
    · push Not at hm_lt
      calc
        |ρ_l - E_rho| ≤ C_A * ((l : ℝ) / (m : ℝ) ^ 2) := hA m l hm hm_lt
        _ = C_A * ((l : ℝ) / (m : ℝ)) / (m : ℝ) := by ring
        _ ≤ (C_A * c₁) / (m : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhigh hC_A_nn) hm_pos.le
        _ ≤ C_A_all / (m : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) hm_pos.le
  have hIL_abs : |I_L| ≤ 1 := by
    have h0 : 0 ≤ I_L := integral_nonneg laplaceKernel_nonneg
    have h1 : I_L ≤ 1 := (integral_mono (integrable_laplaceKernel_of_isFiniteMeasure _)
      (integrable_const 1) laplaceKernel_le_one).trans_eq (by simp)
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hE_abs : |E_rho| ≤ 1 := (abs_of_pos (Real.exp_pos _)).trans_le hE_le1
  have hprod_diff : |ρ_l * I_L - E_rho * I_N| ≤ C_blk / (m : ℝ) := by
    rw [show ρ_l * I_L - E_rho * I_N = (ρ_l - E_rho) * I_L + E_rho * (I_L - I_N) by ring]
    calc
      |(ρ_l - E_rho) * I_L + E_rho * (I_L - I_N)|
          ≤ |ρ_l - E_rho| * |I_L| + |E_rho| * |I_L - I_N| := by
            simpa only [abs_mul] using abs_add_le ((ρ_l - E_rho) * I_L) (E_rho * (I_L - I_N))
      _ ≤ |ρ_l - E_rho| * 1 + 1 * |I_L - I_N| :=
            add_le_add (mul_le_mul_of_nonneg_left hIL_abs (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hE_abs (abs_nonneg _))
      _ ≤ C_A_all / (m : ℝ) + C_B / (m : ℝ) := by
            linarith [hρ_bound, hB m l hm hlow hhigh]
      _ = C_blk / (m : ℝ) := by dsimp only [C_blk]; ring
  rw [show tvPMF (ppmBlockProdPMF C.Q₀ C.Q₁ m l hm) (constProdPMF (constProdPMF C.Q₀ m) l) -
      (1 - 2 * gaussianQ ((1 / 2 : ℝ) * Real.sqrt ((l : ℝ) * C.chiSqWarden / (m : ℝ)))) =
      -(ρ_l * I_L - E_rho * I_N) by linarith [hmid, hgauss_cancel], abs_neg]
  exact hprod_diff

/-- Variational distance approximation for the PPM warden output distribution: when
$n = m\ell + r$ with $0 \le r < \ell$ and $0 < c_0 \le \ell / m \le c_1$,
$\mathbb{V}(P_{Z,\mathrm{PPM}}^{n,\ell}, Q_0^{\otimes n}) =
1 - 2 Q\bigl((\ell / 2)\sqrt{\chi_2(Q_1 \Vert Q_0) / n}\bigr) + O(n^{-1/2})$. -/
theorem theorem1_ppm_tv_approx
    (C : BinaryCovertDMC Y Z) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) :
    ∃ C_TV : ℝ, 0 ≤ C_TV ∧
      ∀ (n m l r : ℕ) (hm : 0 < m) (hml : m * l ≤ n),
        n = m * l + r → r < l →
        c₀ ≤ (l : ℝ) / (m : ℝ) → (l : ℝ) / (m : ℝ) ≤ c₁ →
          |tvPMF (ppmWardenDist C n m l hm hml) (constProdPMF C.Q₀ n) -
            (1 - 2 * gaussianQ (((l : ℝ) / 2) * Real.sqrt (C.chiSqWarden / (n : ℝ))))| ≤
            C_TV / Real.sqrt (n : ℝ) := by
  obtain ⟨C_blk, hC_blk_nn, hblk⟩ := ppmBlockProd_tv_approx C hc₀ hc₀₁
  have hχ : 0 < C.chiSqWarden := C.chiSqWarden_pos
  have hc₁_pos : 0 < c₁ := hc₀.trans_le hc₀₁
  have hden_arg_pos : 0 < (1 / 2 : ℝ) * Real.sqrt (c₀ * C.chiSqWarden) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hc₀ hχ))
  let K_arg : ℝ := (c₁ * C.chiSqWarden / 4) / ((1 / 2 : ℝ) * Real.sqrt (c₀ * C.chiSqWarden))
  let C_Q : ℝ := 2 * (Real.sqrt (2 * Real.pi))⁻¹ * K_arg
  have hC_Q_nn : 0 ≤ C_Q := by positivity
  let C_TV : ℝ := (C_blk + C_Q) * Real.sqrt (2 * c₁)
  refine ⟨C_TV, by positivity, fun n m l r hm hml hn hr hlow hhigh ↦ ?_⟩
  have hl : 0 < l := Nat.zero_lt_of_lt hr
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.mul_pos hm hl) hml)
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set x : ℝ := (1 / 2 : ℝ) * Real.sqrt ((l : ℝ) * C.chiSqWarden / (m : ℝ))
  set y : ℝ := ((l : ℝ) / 2) * Real.sqrt (C.chiSqWarden / (n : ℝ))
  have hx_ge : (1 / 2 : ℝ) * Real.sqrt (c₀ * C.chiSqWarden) ≤ x :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
      rw [show (l : ℝ) * C.chiSqWarden / (m : ℝ) = ((l : ℝ) / (m : ℝ)) * C.chiSqWarden by ring]
      exact mul_le_mul_of_nonneg_right hlow hχ.le)) (by norm_num)
  have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
  have hxy_pos : 0 < x + y := lt_of_lt_of_le hden_arg_pos (by linarith)
  have hn_cast : (n : ℝ) = (m : ℝ) * (l : ℝ) + (r : ℝ) := by rw [hn]; push_cast; rfl
  have hx2_sub_y2 :
      x ^ 2 - y ^ 2 = ((l : ℝ) * C.chiSqWarden / (4 * (m : ℝ))) * ((r : ℝ) / (n : ℝ)) := by
    have hx2 : x ^ 2 = (l : ℝ) * C.chiSqWarden / (4 * (m : ℝ)) := by
      dsimp only [x]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hy2 : y ^ 2 = (l : ℝ) ^ 2 * C.chiSqWarden / (4 * (n : ℝ)) := by
      dsimp only [y]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hn_ne : (m : ℝ) * (l : ℝ) + (r : ℝ) ≠ 0 := by linarith [hn_cast, hn_pos]
    rw [hx2, hy2, hn_cast]; field_simp [hm_pos.ne', hn_ne]; ring
  have hx2_sub_nn : 0 ≤ x ^ 2 - y ^ 2 := by rw [hx2_sub_y2]; positivity
  have hx2_sub_le : x ^ 2 - y ^ 2 ≤ (c₁ * C.chiSqWarden / 4) / (m : ℝ) := by
    have hr_div_n : (r : ℝ) / (n : ℝ) ≤ 1 / (m : ℝ) :=
      (div_le_div₀ hl_pos.le (Nat.cast_le.mpr hr.le) (mul_pos hm_pos hl_pos)
        (by exact_mod_cast hml)).trans_eq (by field_simp [hm_pos.ne', hl_pos.ne'])
    rw [hx2_sub_y2, show ((l : ℝ) * C.chiSqWarden / (4 * (m : ℝ))) * ((r : ℝ) / (n : ℝ)) =
      ((l : ℝ) / (m : ℝ)) * (C.chiSqWarden / 4) * ((r : ℝ) / (n : ℝ)) by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hhigh (by positivity)) hr_div_n
      (by positivity) (by positivity)).trans_eq (by ring)
  have habs_xy : |x - y| ≤ K_arg / (m : ℝ) := by
    have hprod : |x - y| * (x + y) = x ^ 2 - y ^ 2 := by
      have h1 := congrArg abs (sq_sub_sq x y)
      rw [abs_of_nonneg hx2_sub_nn, abs_mul, abs_of_pos hxy_pos, mul_comm (x + y)] at h1
      exact h1.symm
    rw [eq_div_of_mul_eq hxy_pos.ne' hprod]
    exact (div_le_div₀ (by positivity) hx2_sub_le hden_arg_pos (by linarith)).trans_eq
      (by dsimp only [K_arg]; ring)
  have hQ_diff : |(1 - 2 * gaussianQ x) - (1 - 2 * gaussianQ y)| ≤ C_Q / (m : ℝ) := by
    rw [show (1 - 2 * gaussianQ x) - (1 - 2 * gaussianQ y) =
      -(2 * (gaussianQ x - gaussianQ y)) by ring, abs_neg, abs_mul, abs_of_pos two_pos]
    exact ((mul_le_mul_of_nonneg_left (gaussianQ_lipschitz x y) two_pos.le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs_xy (by positivity))
        two_pos.le)).trans_eq (by dsimp only [C_Q]; ring)
  have hinv_m : 1 / (m : ℝ) ≤ Real.sqrt (2 * c₁) / Real.sqrt (n : ℝ) := by
    have hr_le_ml : r ≤ m * l :=
      hr.le.trans (by simpa using Nat.mul_le_mul_right l (Nat.succ_le_of_lt hm))
    have hn_le_2ml : (n : ℝ) ≤ 2 * ((m : ℝ) * (l : ℝ)) := by
      exact_mod_cast (by omega : n ≤ 2 * (m * l))
    have hl_le : (l : ℝ) ≤ c₁ * (m : ℝ) := (div_le_iff₀ hm_pos).mp hhigh
    have hn_real_le : (n : ℝ) ≤ (2 * c₁) * (m : ℝ) ^ 2 :=
      hn_le_2ml.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl_le hm_pos.le) two_pos.le).trans_eq (by ring))
    rw [div_le_div_iff₀ hm_pos hsqrtn_pos, one_mul]
    exact (Real.sqrt_le_sqrt hn_real_le).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hm_pos.le])
  rw [tvPMF_ppmWardenDist_eq C n m l hm hml]
  calc
    |tvPMF (ppmBlockProdPMF C.Q₀ C.Q₁ m l hm) (constProdPMF (constProdPMF C.Q₀ m) l) -
        (1 - 2 * gaussianQ y)|
        ≤ C_blk / (m : ℝ) + C_Q / (m : ℝ) :=
          (abs_sub_le _ (1 - 2 * gaussianQ x) _).trans
            (add_le_add (hblk m l hm hlow hhigh) hQ_diff)
    _ = (C_blk + C_Q) * (1 / (m : ℝ)) := by ring
    _ ≤ (C_blk + C_Q) * (Real.sqrt (2 * c₁) / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_m (by positivity)
    _ = C_TV / Real.sqrt (n : ℝ) := by dsimp only [C_TV]; ring

/-- Specialization of `theorem1_ppm_tv_approx` to Euclidean division
$m = \lfloor n / \ell \rfloor$ and $r = n \bmod \ell$. -/
theorem theorem1_ppm_tv_approx_div
    (C : BinaryCovertDMC Y Z) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) :
    ∃ C_TV : ℝ, 0 ≤ C_TV ∧
      ∀ (n l : ℕ) (hm : 0 < n / l),
        c₀ ≤ (l : ℝ) / ((n / l : ℕ) : ℝ) → (l : ℝ) / ((n / l : ℕ) : ℝ) ≤ c₁ →
          |tvPMF (ppmWardenDist C n (n / l) l hm (Nat.div_mul_le_self n l))
              (constProdPMF C.Q₀ n) -
            (1 - 2 * gaussianQ (((l : ℝ) / 2) * Real.sqrt (C.chiSqWarden / (n : ℝ))))| ≤
            C_TV / Real.sqrt (n : ℝ) := by
  obtain ⟨C_TV, hC_TV_nn, hTV⟩ := theorem1_ppm_tv_approx C hc₀ hc₀₁
  refine ⟨C_TV, hC_TV_nn, fun n l hm hlow hhigh ↦ ?_⟩
  have hl : 0 < l := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm
  exact hTV n (n / l) l (n % l) hm (Nat.div_mul_le_self n l)
    (Nat.div_add_mod' n l).symm (Nat.mod_lt n hl) hlow hhigh

end PPMVariationalApproximation

end Papers.arxiv_2609_24675

end
