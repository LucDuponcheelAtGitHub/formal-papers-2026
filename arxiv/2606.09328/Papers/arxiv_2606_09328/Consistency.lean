module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pauliina Ilmonen, Milla Laurikkala,
Enrica Pirozzi, Luigia Caputo, and Lauri Viitasaari, "Parameter estimation in generalized
fractional neuronal models", arXiv:2606.09328 (v1), https://arxiv.org/abs/2606.09328.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2606_09328.Model

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Small-Time Consistency and Error Bounds for `(hatAlpha, hatA)`

Formalizes Theorem 2.3 and Remark 2.2 of `manuscript-final.tex`
(`arXiv:2606.09328v1`), establishing small-time asymptotic decompositions, quantitative error rates
$|\hat\alpha_t - \alpha| \le C t^\alpha$ and $|\hat A_t - A| \le C t^\alpha |\log t|$ on a
non-empty small-time observation window $(0, t_0 / 2]$, almost-sure convergence as $t \to 0^+$, and
instantiation on the canonical fractional-Brownian-motion neuronal model.

## Main declarations

* `Papers.arxiv_2606_09328.smallTimeRemainder`,
  `Papers.arxiv_2606_09328.one_sub_fractionalNeuronalState_eq`,
  `Papers.arxiv_2606_09328.abs_smallTimeRemainder_le`
* `Papers.arxiv_2606_09328.log_one_sub_fractionalNeuronalState_eq`,
  `Papers.arxiv_2606_09328.hatAlpha_eq_log_ratio_of_le`
* `Papers.arxiv_2606_09328.exists_smallTime_hatAlpha_sub_le`,
  `Papers.arxiv_2606_09328.exists_smallTime_hatA_sub_le`,
  `Papers.arxiv_2606_09328.exists_smallTime_consistency_pathwise`,
  `Papers.arxiv_2606_09328.tendsto_hatAlpha_nhdsWithin_zero`,
  `Papers.arxiv_2606_09328.tendsto_hatA_nhdsWithin_zero`
* `Papers.arxiv_2606_09328.ae_smallTime_consistency`,
  `Papers.arxiv_2606_09328.fbm_smallTime_consistency`,
  `Papers.arxiv_2606_09328.consistency_at_zero_counterexample`

## Source correspondence

* `manuscript-final.tex` (`arXiv:2606.09328v1`):
  * Section 2, Remark 2.2 and small-time decomposition Eqs. (2.11)–(2.13)
    (`manuscript-final.tex:242-249,290-312`): `smallTimeRemainder`,
    `one_sub_fractionalNeuronalState_eq`, `abs_smallTimeRemainder_le`,
    `log_one_sub_fractionalNeuronalState_eq`.
  * Section 2, Theorem 2.3 and Eqs. (2.9)–(2.10) (`manuscript-final.tex:272-287`):
    `exists_smallTime_hatAlpha_sub_le`, `exists_smallTime_hatA_sub_le`,
    `exists_smallTime_consistency_pathwise`, `tendsto_hatAlpha_nhdsWithin_zero`,
    `tendsto_hatA_nhdsWithin_zero`, `ae_smallTime_consistency`, `fbm_smallTime_consistency`,
    `consistency_at_zero_counterexample`.

## Formalization notes

* In Section 2, Theorem 2.3 (`manuscript-final.tex:272-287`), the estimates
  $|\hat\alpha_t - \alpha| \le C_\omega t^\alpha$ and
  $|\hat A_t - A| \le C_\omega t^\alpha |\log t|$ are stated for all $t \in [0, 1]$ rather than on
  the small-time window $(0, t_0(\omega) / 2]$ constructed in the proof. At $t = 0$, the indicator
  $V_0 < 1$ fails so $\hat\alpha_0 = 0$, $\hat A_0 = 0$, and both bounds fail unconditionally
  (`consistency_at_zero_counterexample`); on $(t_0(\omega) / 2, 1]$, a positive forcing $\eta$ can
  drive $1 - V_t$ through $0$, causing $\log(1 - V_t)$ inside $\hat\alpha_t$ to blow up while
  $t^\alpha \ge (t_0(\omega) / 2)^\alpha > 0$. Both bounds hold uniformly on $(0, t_0(\omega) / 2]$
  and yield almost-sure convergence as $t \to 0^+$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2606_09328

/-! ### 1. Small-Time Asymptotic Remainder of `1 - V_t` -/

/-- Small-time asymptotic remainder $E(t)$ in the expansion
$1 - V_t = \frac{-A t^\alpha}{\Gamma(1 + \alpha)} - E(t)$ (Eq. (2.11)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def smallTimeRemainder (α A : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  fractionalNeuronalState α A η t - 1 - A * t ^ α / Real.Gamma (1 + α)

theorem smallTimeRemainder_def (α A : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    smallTimeRemainder α A η t =
      fractionalNeuronalState α A η t - 1 - A * t ^ α / Real.Gamma (1 + α) := rfl

/-- Exact decomposition $1 - V_t = \frac{-A t^\alpha}{\Gamma(1 + \alpha)} - E(t)$
(Eq. (2.11)). -/
theorem one_sub_fractionalNeuronalState_eq (α A : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    1 - fractionalNeuronalState α A η t =
      -A * t ^ α / Real.Gamma (1 + α) - smallTimeRemainder α A η t := by
  rw [smallTimeRemainder_def]; ring

/-- Explicit expression for `smallTimeRemainder` at `t > 0` in terms of the quadratic
Mittag-Leffler remainder and the forced Mittag-Leffler convolution. -/
theorem smallTimeRemainder_of_pos {t : ℝ} (ht : 0 < t) (α A : ℝ) (η : ℝ → ℝ) :
    smallTimeRemainder α A η t =
      (Real.mittagLefflerOne α (A * t ^ α) - 1 - A * t ^ α / Real.Gamma (1 + α)) +
        mittagLefflerConv α A η t := by
  rw [smallTimeRemainder_def, fractionalNeuronalState_of_pos ht]; ring

private lemma abs_mittagLefflerConv_le_rpow_add {α A T : ℝ} {C H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hA : A ≤ 0) (hη0 : η 0 = 0)
    (hη : HolderOnWith C H η (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |mittagLefflerConv α A η t| ≤ ((C : ℝ) / Real.Gamma (1 + α)) * t ^ ((H : ℝ) + α) := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [mittagLefflerConv_of_le η le_rfl,
      Real.zero_rpow (by positivity : (H : ℝ) + α ≠ 0)]
  · rw [mittagLefflerConv_eq_reverse]
    have hγα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hγ1α : Real.Gamma (1 + α) = α * Real.Gamma α := by
      rw [add_comm]; exact Real.Gamma_add_one hα0.ne'
    have hK_int : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioo 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hK_val : ∫ s in Ioo (0 : ℝ) t, s ^ (α - 1) = t ^ α / α := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1))]
      simp only [sub_add_cancel]
      rw [Real.zero_rpow hα0.ne']
      ring
    let B : ℝ := (Real.Gamma α)⁻¹ * ((C : ℝ) * t ^ (H : ℝ))
    have hdom : ∀ s ∈ Ioo (0 : ℝ) t,
        ‖s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α) * η (t - s)‖ ≤ B * s ^ (α - 1) := by
      intro s hs
      have hξ : 0 ≤ (-A) * s ^ α := mul_nonneg (neg_nonneg.mpr hA) (Real.rpow_nonneg hs.1.le _)
      have hAs_eq : A * s ^ α = -((-A) * s ^ α) := by ring
      have hml_nonneg : 0 ≤ Real.mittagLeffler α α (A * s ^ α) := by
        rw [hAs_eq]
        exact (Real.mittagLeffler_neg_pos hα0 hα1 le_rfl hξ).le
      have hml_le : Real.mittagLeffler α α (A * s ^ α) ≤ (Real.Gamma α)⁻¹ := by
        rw [hAs_eq]
        exact Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1 le_rfl hξ
      have hη_le : |η (t - s)| ≤ (C : ℝ) * t ^ (H : ℝ) := by
        have hts_mem : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
        have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
        have hd := hη.dist_le hts_mem h0_mem
        rw [hη0, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero,
          abs_of_nonneg (sub_nonneg.mpr hs.2.le)] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le) (by linarith [hs.1]) H.coe_nonneg)
          C.coe_nonneg)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _),
        abs_of_nonneg hml_nonneg]
      have hnonneg_lhs : 0 ≤ s ^ (α - 1) * (Real.Gamma α)⁻¹ :=
        mul_nonneg (Real.rpow_nonneg hs.1.le _) (inv_nonneg.mpr hγα.le)
      calc s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α) * |η (t - s)|
          ≤ s ^ (α - 1) * (Real.Gamma α)⁻¹ * ((C : ℝ) * t ^ (H : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hml_le (Real.rpow_nonneg hs.1.le _))
              hη_le (abs_nonneg _) hnonneg_lhs
        _ = B * s ^ (α - 1) := by dsimp only [B]; ring
    have hint_le : ‖∫ s in Ioo (0 : ℝ) t,
        s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α) * η (t - s)‖ ≤
        ∫ s in Ioo (0 : ℝ) t, B * s ^ (α - 1) :=
      norm_integral_le_of_norm_le (hK_int.const_mul B)
        ((ae_restrict_mem measurableSet_Ioo).mono hdom)
    rw [Real.norm_eq_abs, integral_const_mul, hK_val] at hint_le
    refine hint_le.trans_eq ?_
    dsimp only [B]; rw [hγ1α, Real.rpow_add ht_pos]; field_simp

/-- **Quadratic small-time remainder bound** (Eq. (2.13)): for `0 < α < H ≤ 1`,
`A < 0`, `η 0 = 0`, and `HolderOnWith Cη H η (Icc 0 1)`,
$|E(t)| \le \bigl(\frac{A^2}{\Gamma(2\alpha + 1)} + \frac{C_\eta}{\Gamma(1 + \alpha)}\bigr)
t^{2\alpha}$ for all $t \in [0, 1]$. -/
theorem abs_smallTimeRemainder_le {α A : ℝ} {Cη H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1) (hA : A < 0)
    (hη0 : η 0 = 0) (hη : HolderOnWith Cη H η (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |smallTimeRemainder α A η t| ≤
      (A ^ 2 / Real.Gamma (2 * α + 1) + (Cη : ℝ) / Real.Gamma (1 + α)) * t ^ (2 * α) := by
  have hα1 : α < 1 := lt_of_lt_of_le hαH hH1
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [smallTimeRemainder_def, fractionalNeuronalState_zero, Real.zero_rpow hα0.ne',
      Real.zero_rpow (by positivity : 2 * α ≠ 0)]
  · rw [smallTimeRemainder_of_pos ht_pos]
    have hdet := Real.abs_mittagLefflerOne_mul_rpow_sub_one_sub_le hα0 hα1.le hA.le ht.1
    have hconv := abs_mittagLefflerConv_le_rpow_add hα0 hα1.le hA.le hη0 hη ht
    have hrpow_le : t ^ ((H : ℝ) + α) ≤ t ^ (2 * α) :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 (by linarith)
    have hconv2 : |mittagLefflerConv α A η t| ≤ ((Cη : ℝ) / Real.Gamma (1 + α)) * t ^ (2 * α) :=
      hconv.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
    calc |(Real.mittagLefflerOne α (A * t ^ α) - 1 - A * t ^ α / Real.Gamma (1 + α)) +
            mittagLefflerConv α A η t|
        ≤ |Real.mittagLefflerOne α (A * t ^ α) - 1 - A * t ^ α / Real.Gamma (1 + α)| +
            |mittagLefflerConv α A η t| := abs_add_le _ _
      _ ≤ (A ^ 2 / Real.Gamma (2 * α + 1)) * t ^ (2 * α) +
            ((Cη : ℝ) / Real.Gamma (1 + α)) * t ^ (2 * α) := add_le_add hdet hconv2
      _ = (A ^ 2 / Real.Gamma (2 * α + 1) + (Cη : ℝ) / Real.Gamma (1 + α)) * t ^ (2 * α) := by
          ring

/-! ### 2. Small-Time Positivity, Log-Ratio Formula, and Estimator Error Bounds -/

private lemma abs_log_one_add_le_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx_lo : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hx_hi : x ≤ 1 / 2 := (abs_le.mp hx).2
  have h1x : 1 / 2 ≤ 1 + x := by linarith
  have h1x_pos : 0 < 1 + x := by linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hinv : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
    rw [Real.log_inv] at hinv
    have hfrac : (1 + x)⁻¹ - 1 = (-x) / (1 + x) := by
      field_simp [h1x_pos.ne']; ring
    have hquot : (-x) / (1 + x) ≤ 2 * |x| := by
      rw [div_le_iff₀ h1x_pos]
      nlinarith [neg_le_abs x, abs_nonneg x]
    linarith
  · have hlog : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos h1x_pos]
    nlinarith [le_abs_self x, abs_nonneg x]

private lemma smallTimeRatio_le_half {α A K t : ℝ} (hα : 0 < α) (hA : A < 0) (hK : 0 < K)
    (ht0 : 0 < t)
    (ht_le : t ≤ ((-A) / (2 * Real.Gamma (1 + α) * K)) ^ (1 / α)) :
    Real.Gamma (1 + α) * K * t ^ α / (-A) ≤ 1 / 2 := by
  have hγ : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hnegA : 0 < -A := neg_pos.mpr hA
  have hbase_nonneg : 0 ≤ (-A) / (2 * Real.Gamma (1 + α) * K) := by positivity
  have hrpow : t ^ α ≤ (-A) / (2 * Real.Gamma (1 + α) * K) := by
    calc t ^ α ≤ (((-A) / (2 * Real.Gamma (1 + α) * K)) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow ht0.le ht_le hα.le
      _ = (-A) / (2 * Real.Gamma (1 + α) * K) := by
          rw [← Real.rpow_mul hbase_nonneg, one_div_mul_cancel hα.ne', Real.rpow_one]
  rw [div_le_iff₀ hnegA]
  rw [le_div_iff₀ (by positivity)] at hrpow
  linarith

/-- **Logarithmic small-time asymptotic identity** (Remark 2.2): whenever `0 < α`, `A < 0`, `0 < t`,
and $|E(t)| \le \frac{-A t^\alpha}{2\Gamma(1 + \alpha)}$, we have $1 - V_t > 0$ and
$\log(1 - V_t) = \log\bigl(\frac{-A}{\Gamma(1 + \alpha)}\bigr) + \alpha \log t +
\log\bigl(1 + \frac{\Gamma(1 + \alpha) E(t)}{A t^\alpha}\bigr)$. -/
theorem log_one_sub_fractionalNeuronalState_eq {α A : ℝ} (hα : 0 < α) (hA : A < 0) (η : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t)
    (hE : |smallTimeRemainder α A η t| ≤ (-A) * t ^ α / (2 * Real.Gamma (1 + α))) :
    0 < 1 - fractionalNeuronalState α A η t ∧
      Real.log (1 - fractionalNeuronalState α A η t) =
        Real.log ((-A) / Real.Gamma (1 + α)) + α * Real.log t +
          Real.log (1 + Real.Gamma (1 + α) * smallTimeRemainder α A η t / (A * t ^ α)) := by
  have hγ : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hnegA : 0 < -A := neg_pos.mpr hA
  set δ : ℝ := Real.Gamma (1 + α) * smallTimeRemainder α A η t / (A * t ^ α)
  have hδ_abs : |δ| ≤ 1 / 2 := by
    dsimp only [δ]
    rw [abs_div, abs_mul, abs_of_pos hγ, abs_mul, abs_of_neg hA, abs_of_pos htα,
      div_le_iff₀ (mul_pos hnegA htα)]
    rw [le_div_iff₀ (by positivity)] at hE
    linarith
  have h1δ_pos : 0 < 1 + δ := by linarith [(abs_le.mp hδ_abs).1]
  have hfac : 1 - fractionalNeuronalState α A η t =
      ((-A) / Real.Gamma (1 + α)) * t ^ α * (1 + δ) := by
    rw [one_sub_fractionalNeuronalState_eq]
    dsimp only [δ]
    field_simp [hγ.ne', hA.ne, htα.ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [hfac]
    exact mul_pos (mul_pos (div_pos hnegA hγ) htα) h1δ_pos
  · rw [hfac, Real.log_mul (mul_pos (div_pos hnegA hγ) htα).ne' h1δ_pos.ne',
      Real.log_mul (div_pos hnegA hγ).ne' htα.ne', Real.log_rpow ht]

/-- **Active-branch log-ratio representation of `hatAlpha`**: whenever `0 < α`, `A < 0`,
`0 < t`, and the remainder bound holds at both `t` and `2 * t`,
$\hat\alpha(V)(t) - \alpha = \frac{1}{\log 2}\bigl(\log(1 + \delta(2t)) -
\log(1 + \delta(t))\bigr)$. -/
theorem hatAlpha_eq_log_ratio_of_le {α A : ℝ} (hα : 0 < α) (hA : A < 0) (η : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t)
    (hE1 : |smallTimeRemainder α A η t| ≤ (-A) * t ^ α / (2 * Real.Gamma (1 + α)))
    (hE2 : |smallTimeRemainder α A η (2 * t)| ≤ (-A) * (2 * t) ^ α / (2 * Real.Gamma (1 + α))) :
    hatAlpha (fractionalNeuronalState α A η) t - α =
      (Real.log (1 + Real.Gamma (1 + α) * smallTimeRemainder α A η (2 * t) / (A * (2 * t) ^ α)) -
        Real.log (1 + Real.Gamma (1 + α) * smallTimeRemainder α A η t / (A * t ^ α))) /
          Real.log 2 := by
  obtain ⟨hpos1, hlog1⟩ := log_one_sub_fractionalNeuronalState_eq hα hA η ht hE1
  obtain ⟨hpos2, hlog2⟩ := log_one_sub_fractionalNeuronalState_eq hα hA η (by positivity) hE2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hatAlpha_of_lt_one (by linarith) (by linarith), hlog1, hlog2,
    Real.log_mul (by norm_num) ht.ne']
  field_simp [hlog2_pos.ne']
  ring

/-- **Small-time quantitative bound for `hatAlpha`** (Eq. (2.9)): for
`0 < α < H ≤ 1`, `A < 0`, `η 0 = 0`, and `HolderOnWith Cη H η (Icc 0 1)`, there exist `t₀ > 0`
and `C > 0` such that $|\hat\alpha(V)(t) - \alpha| \le C t^\alpha$ for all $t \in (0, t_0 / 2]$. -/
theorem exists_smallTime_hatAlpha_sub_le {α A : ℝ} {Cη H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1) (hA : A < 0)
    (hη0 : η 0 = 0) (hη : HolderOnWith Cη H η (Icc 0 1)) :
    ∃ t₀ > 0, ∃ C > 0, ∀ t ∈ Ioc 0 (t₀ / 2),
      |hatAlpha (fractionalNeuronalState α A η) t - α| ≤ C * t ^ α := by
  have hγ : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hγ2 : 0 < Real.Gamma (2 * α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hnegA : 0 < -A := neg_pos.mpr hA
  let KE : ℝ := A ^ 2 / Real.Gamma (2 * α + 1) + (Cη : ℝ) / Real.Gamma (1 + α) + 1
  have hKE : 0 < KE := by dsimp only [KE]; positivity
  let t₀ : ℝ := min 1 (((-A) / (2 * Real.Gamma (1 + α) * KE)) ^ (1 / α))
  have ht₀ : 0 < t₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  let C : ℝ := (2 / Real.log 2) * (Real.Gamma (1 + α) * KE / (-A)) * (2 ^ α + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨t₀, ht₀, C, hC, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_le_t₀ : t ≤ t₀ := ht.2.trans (half_le_self ht₀.le)
  have h2t_pos : 0 < 2 * t := by positivity
  have h2t_le_t₀ : 2 * t ≤ t₀ := by linarith [ht.2]
  have hrem_le : ∀ u ∈ Ioc (0 : ℝ) t₀, |smallTimeRemainder α A η u| ≤ KE * u ^ (2 * α) := by
    intro u hu
    have hu1 : u ≤ 1 := hu.2.trans (min_le_left _ _)
    exact (abs_smallTimeRemainder_le hα0 hαH hH1 hA hη0 hη ⟨hu.1.le, hu1⟩).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [KE]; linarith)
        (Real.rpow_nonneg hu.1.le _))
  have hδ_bound : ∀ u ∈ Ioc (0 : ℝ) t₀,
      |Real.Gamma (1 + α) * smallTimeRemainder α A η u / (A * u ^ α)| ≤
        (Real.Gamma (1 + α) * KE / (-A)) * u ^ α ∧
      |Real.Gamma (1 + α) * smallTimeRemainder α A η u / (A * u ^ α)| ≤ 1 / 2 := by
    intro u hu
    have huα : 0 < u ^ α := Real.rpow_pos_of_pos hu.1 α
    have hrem_u := hrem_le u hu
    have hpow_split : u ^ (2 * α) = u ^ α * u ^ α := by
      rw [two_mul, Real.rpow_add hu.1]
    have h1 : |Real.Gamma (1 + α) * smallTimeRemainder α A η u / (A * u ^ α)| ≤
        (Real.Gamma (1 + α) * KE / (-A)) * u ^ α := by
      rw [abs_div, abs_mul, abs_of_pos hγ, abs_mul, abs_of_neg hA, abs_of_pos huα,
        div_le_iff₀ (mul_pos hnegA huα)]
      calc Real.Gamma (1 + α) * |smallTimeRemainder α A η u|
          ≤ Real.Gamma (1 + α) * (KE * u ^ (2 * α)) :=
            mul_le_mul_of_nonneg_left hrem_u hγ.le
        _ = (Real.Gamma (1 + α) * KE / (-A)) * u ^ α * (-A * u ^ α) := by
            rw [hpow_split]; field_simp [hnegA.ne']; rw [div_self hA.ne]
    have h2 : (Real.Gamma (1 + α) * KE / (-A)) * u ^ α ≤ 1 / 2 := by
      have hsim := smallTimeRatio_le_half hα0 hA hKE hu.1 (hu.2.trans (min_le_right _ _))
      linarith [show Real.Gamma (1 + α) * KE * u ^ α / (-A) =
        (Real.Gamma (1 + α) * KE / (-A)) * u ^ α by ring]
    exact ⟨h1, h1.trans h2⟩
  obtain ⟨hδ1_le, hδ1_half⟩ := hδ_bound t ⟨ht_pos, ht_le_t₀⟩
  obtain ⟨hδ2_le, hδ2_half⟩ := hδ_bound (2 * t) ⟨h2t_pos, h2t_le_t₀⟩
  have hE1 : |smallTimeRemainder α A η t| ≤ (-A) * t ^ α / (2 * Real.Gamma (1 + α)) := by
    have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht_pos α
    rw [abs_div, abs_mul, abs_of_pos hγ, abs_mul, abs_of_neg hA, abs_of_pos htα,
      div_le_iff₀ (mul_pos hnegA htα)] at hδ1_half
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hE2 : |smallTimeRemainder α A η (2 * t)| ≤
      (-A) * (2 * t) ^ α / (2 * Real.Gamma (1 + α)) := by
    have h2tα : 0 < (2 * t) ^ α := Real.rpow_pos_of_pos h2t_pos α
    rw [abs_div, abs_mul, abs_of_pos hγ, abs_mul, abs_of_neg hA, abs_of_pos h2tα,
      div_le_iff₀ (mul_pos hnegA h2tα)] at hδ2_half
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [hatAlpha_eq_log_ratio_of_le hα0 hA η ht_pos hE1 hE2, abs_div, abs_of_pos hlog2_pos,
    div_le_iff₀ hlog2_pos]
  calc |Real.log (1 + Real.Gamma (1 + α) * smallTimeRemainder α A η (2 * t) / (A * (2 * t) ^ α)) -
          Real.log (1 + Real.Gamma (1 + α) * smallTimeRemainder α A η t / (A * t ^ α))|
      ≤ |Real.log (1 + Real.Gamma (1 + α) * smallTimeRemainder α A η (2 * t) / (A * (2 * t) ^ α))| +
          |Real.log (1 + Real.Gamma (1 + α) * smallTimeRemainder α A η t / (A * t ^ α))| :=
        abs_sub _ _
    _ ≤ 2 * |Real.Gamma (1 + α) * smallTimeRemainder α A η (2 * t) / (A * (2 * t) ^ α)| +
          2 * |Real.Gamma (1 + α) * smallTimeRemainder α A η t / (A * t ^ α)| :=
        add_le_add (abs_log_one_add_le_two_mul hδ2_half) (abs_log_one_add_le_two_mul hδ1_half)
    _ ≤ 2 * ((Real.Gamma (1 + α) * KE / (-A)) * (2 * t) ^ α) +
          2 * ((Real.Gamma (1 + α) * KE / (-A)) * t ^ α) :=
        add_le_add (mul_le_mul_of_nonneg_left hδ2_le (by norm_num))
          (mul_le_mul_of_nonneg_left hδ1_le (by norm_num))
    _ = C * t ^ α * Real.log 2 := by
        rw [Real.mul_rpow (by norm_num) ht_pos.le]
        dsimp only [C]
        field_simp [hlog2_pos.ne']
        ring

private lemma abs_exp_sub_one_le_mul_exp_abs (y : ℝ) :
    |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  have h1 : 1 - Real.exp (-|y|) ≤ |y| := by linarith [Real.add_one_le_exp (-|y|)]
  have h2 : Real.exp (-|y|) ≤ Real.exp y := Real.exp_le_exp.mpr (neg_abs_le y)
  have h3 : |y| ≤ |y| * Real.exp |y| :=
    le_mul_of_one_le_right (abs_nonneg y) (Real.one_le_exp (abs_nonneg y))
  have h4 : Real.exp |y| - 1 ≤ |y| * Real.exp |y| := by
    have h6 : Real.exp |y| * (1 - Real.exp (-|y|)) = Real.exp |y| - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos |y|]
  have hexp_le : Real.exp y - 1 ≤ Real.exp |y| - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (le_abs_self y)) 1
  rw [abs_le]
  exact ⟨by linarith, hexp_le.trans h4⟩

private lemma rpow_mul_abs_log_le_inv {α t : ℝ} (hα : 0 < α) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ α * |Real.log t| ≤ 1 / α := by
  have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  rw [abs_of_nonpos hlog_nonpos]
  let u : ℝ := -α * Real.log t
  have hu_nonneg : 0 ≤ u := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hα.le) hlog_nonpos
  have hu_le : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hexp_u : Real.exp u = (t ^ α)⁻¹ := by
    dsimp only [u]
    rw [Real.rpow_def_of_pos ht0, ← Real.exp_neg]
    congr 1; ring
  rw [hexp_u] at hu_le
  have hmul : u * t ^ α ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hu_le (Real.rpow_nonneg ht0.le α)
    rwa [inv_mul_cancel₀ (Real.rpow_pos_of_pos ht0 α).ne'] at h
  rw [le_div_iff₀ hα]
  linarith [show t ^ α * -Real.log t * α = u * t ^ α by dsimp only [u]; ring]

private lemma lipschitzOnWith_real_dist_le {L : ℝ≥0} {f : ℝ → ℝ} {s : Set ℝ}
    (hf : LipschitzOnWith L f s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ (L : ℝ) * |x - y| := by
  have h : edist (f x) (f y) ≤ (L : ℝ≥0∞) * edist x y := hf hx hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg L)] at h
  simpa [Real.dist_eq] using (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private lemma exists_lipschitzOnWith_gamma_Icc {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ L : ℝ≥0, LipschitzOnWith L Real.Gamma (Icc a b) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff_c : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz ↦
    (Complex.differentiableAt_Gamma z fun m hm ↦ by
      have hre : z.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
      have hz_pos : 0 < z.re := hz
      linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]).differentiableWithinAt
  have hcontdiff_c : ContDiffOn ℂ 1 Complex.Gamma {z : ℂ | 0 < z.re} :=
    hdiff_c.contDiffOn hopen
  have hcontdiff_r : ContDiffOn ℝ 1 Real.Gamma (Ioi 0) := by
    have h1 : ContDiffOn ℝ 1 (Complex.reCLM ∘ Complex.Gamma ∘ Complex.ofRealCLM) (Ioi 0) :=
      Complex.reCLM.contDiff.comp_contDiffOn
        ((hcontdiff_c.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn
          fun x hx ↦ by simpa using hx)
    refine h1.congr fun x _ ↦ ?_
    simp [Function.comp_apply, Complex.Gamma_ofReal]
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha hx.1
  have hderiv_cont : ContinuousOn (deriv Real.Gamma) (Icc a b) :=
    (hcontdiff_r.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont
  let L : ℝ≥0 := Real.toNNReal (max M 0)
  refine ⟨L, (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx ↦ (((hcontdiff_r.differentiableOn one_ne_zero) x (hsub hx)).differentiableAt
      (isOpen_Ioi.mem_nhds (hsub hx))).hasDerivAt.hasDerivWithinAt)
    (fun x hx ↦ ?_)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
  exact (hM x hx).trans (le_max_left M 0)

/-- **Small-time quantitative bound for `hatA`** (Eq. (2.10)): for
`0 < α < H ≤ 1`, `A < 0`, `η 0 = 0`, and `HolderOnWith Cη H η (Icc 0 1)`, there exist `t₀ > 0`
and `C > 0` such that $|\hat A(V)(t) - A| \le C t^\alpha |\log t|$ for all $t \in (0, t_0 / 2]$. -/
theorem exists_smallTime_hatA_sub_le {α A : ℝ} {Cη H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1) (hA : A < 0)
    (hη0 : η 0 = 0) (hη : HolderOnWith Cη H η (Icc 0 1)) :
    ∃ t₀ > 0, ∃ C > 0, ∀ t ∈ Ioc 0 (t₀ / 2),
      |hatA (fractionalNeuronalState α A η) t - A| ≤ C * (t ^ α * |Real.log t|) := by
  obtain ⟨t₁, ht₁, C₁, hC₁, hα_est⟩ :=
    exists_smallTime_hatAlpha_sub_le hα0 hαH hH1 hA hη0 hη
  have hγ : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hγ2 : 0 < Real.Gamma (2 * α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hnegA : 0 < -A := neg_pos.mpr hA
  let KE : ℝ := A ^ 2 / Real.Gamma (2 * α + 1) + (Cη : ℝ) / Real.Gamma (1 + α) + 1
  have hKE : 0 < KE := by dsimp only [KE]; positivity
  let t₀ : ℝ := min (min 1 t₁) ((α / (2 * C₁)) ^ (1 / α))
  have ht₀ : 0 < t₀ := lt_min (lt_min zero_lt_one ht₁) (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨LΓ, hLΓ⟩ := exists_lipschitzOnWith_gamma_Icc
    (a := 1 + α / 2) (b := 1 + 3 * α / 2) (by linarith) (by linarith)
  let MΓ : ℝ := Real.Gamma (1 + α) + (LΓ : ℝ) * (α / 2)
  have hMΓ : 0 < MΓ := by dsimp only [MΓ]; positivity
  let Epow : ℝ := Real.exp (C₁ / α)
  have hEpow : 0 < Epow := Real.exp_pos _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ :=
    ((LΓ : ℝ) * C₁ / Real.Gamma (1 + α)) * (1 + Epow) * (-A) / Real.log 2 +
      (C₁ * Epow) * (-A) + MΓ * (1 + Epow) * KE / Real.log 2 + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨t₀, ht₀, C, hC, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_half_t₀ : t ≤ t₀ / 2 := ht.2
  have ht_le_t₀ : t ≤ t₀ := ht_half_t₀.trans (half_le_self ht₀.le)
  have ht_le_one : t ≤ 1 := ht_le_t₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht_le_half : t ≤ 1 / 2 := by
    linarith [show t₀ ≤ 1 from (min_le_left _ _).trans (min_le_left _ _)]
  have ht_mem_t₁ : t ∈ Ioc 0 (t₁ / 2) :=
    ⟨ht_pos, ht_half_t₀.trans (div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num))⟩
  have hα_diff : |hatAlpha (fractionalNeuronalState α A η) t - α| ≤ C₁ * t ^ α := hα_est t ht_mem_t₁
  have hα_half : |hatAlpha (fractionalNeuronalState α A η) t - α| ≤ α / 2 := by
    have hbase : 0 ≤ α / (2 * C₁) := by positivity
    have hrpow : t ^ α ≤ α / (2 * C₁) := by
      calc t ^ α ≤ ((α / (2 * C₁)) ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow ht_pos.le (ht_le_t₀.trans (min_le_right _ _)) hα0.le
        _ = α / (2 * C₁) := by
            rw [← Real.rpow_mul hbase, one_div_mul_cancel hα0.ne', Real.rpow_one]
    calc |hatAlpha (fractionalNeuronalState α A η) t - α| ≤ C₁ * t ^ α := hα_diff
      _ ≤ C₁ * (α / (2 * C₁)) := mul_le_mul_of_nonneg_left hrpow hC₁.le
      _ = α / 2 := by field_simp [hC₁.ne']
  have h1αHat_mem : 1 + hatAlpha (fractionalNeuronalState α A η) t ∈
      Icc (1 + α / 2) (1 + 3 * α / 2) := by
    have hbounds := abs_le.mp hα_half
    exact ⟨by linarith, by linarith⟩
  have h1α_mem : 1 + α ∈ Icc (1 + α / 2) (1 + 3 * α / 2) := ⟨by linarith, by linarith⟩
  have hΓ_diff : |Real.Gamma (1 + hatAlpha (fractionalNeuronalState α A η) t) -
      Real.Gamma (1 + α)| ≤ (LΓ : ℝ) * (C₁ * t ^ α) := by
    have hlip := lipschitzOnWith_real_dist_le hLΓ h1αHat_mem h1α_mem
    rw [show (1 + hatAlpha (fractionalNeuronalState α A η) t) -
      (1 + α) = hatAlpha (fractionalNeuronalState α A η) t - α by ring] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hα_diff LΓ.coe_nonneg)
  have hΓ_bound : |Real.Gamma (1 + hatAlpha (fractionalNeuronalState α A η) t)| ≤ MΓ := by
    have hlip := lipschitzOnWith_real_dist_le hLΓ h1αHat_mem h1α_mem
    rw [show (1 + hatAlpha (fractionalNeuronalState α A η) t) -
      (1 + α) = hatAlpha (fractionalNeuronalState α A η) t - α by ring] at hlip
    have hle : |Real.Gamma (1 + hatAlpha (fractionalNeuronalState α A η) t) -
        Real.Gamma (1 + α)| ≤ (LΓ : ℝ) * (α / 2) :=
      hlip.trans (mul_le_mul_of_nonneg_left hα_half LΓ.coe_nonneg)
    have hγ_abs : |Real.Gamma (1 + α)| = Real.Gamma (1 + α) := abs_of_pos hγ
    calc |Real.Gamma (1 + hatAlpha (fractionalNeuronalState α A η) t)|
        = |(Real.Gamma (1 + hatAlpha (fractionalNeuronalState α A η) t) - Real.Gamma (1 + α)) +
            Real.Gamma (1 + α)| := by ring_nf
      _ ≤ |Real.Gamma (1 + hatAlpha (fractionalNeuronalState α A η) t) - Real.Gamma (1 + α)| +
            |Real.Gamma (1 + α)| := abs_add_le _ _
      _ ≤ (LΓ : ℝ) * (α / 2) + Real.Gamma (1 + α) := by rw [hγ_abs]; exact add_le_add hle le_rfl
      _ = MΓ := by dsimp only [MΓ]; ring
  have hlogt_ge : Real.log 2 ≤ |Real.log t| := by
    have hlogt_le : Real.log t ≤ Real.log (1 / 2) := Real.log_le_log ht_pos ht_le_half
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [abs_of_nonpos (Real.log_nonpos ht_pos.le ht_le_one)]
    linarith
  have hpow_diff_bound :
      |t ^ (α - hatAlpha (fractionalNeuronalState α A η) t) - 1| ≤
        (C₁ * Epow) * (t ^ α * |Real.log t|) ∧
      t ^ (α - hatAlpha (fractionalNeuronalState α A η) t) ≤ 1 + Epow := by
    set y : ℝ := (α - hatAlpha (fractionalNeuronalState α A η) t) * Real.log t
    have hy_eq : t ^ (α - hatAlpha (fractionalNeuronalState α A η) t) = Real.exp y :=
      (Real.rpow_def_of_pos ht_pos _).trans (by dsimp only [y]; ring_nf)
    have hy_abs : |y| ≤ C₁ * (t ^ α * |Real.log t|) := by
      dsimp only [y]
      rw [abs_mul, abs_sub_comm]
      calc |hatAlpha (fractionalNeuronalState α A η) t - α| * |Real.log t|
          ≤ (C₁ * t ^ α) * |Real.log t| :=
            mul_le_mul_of_nonneg_right hα_diff (abs_nonneg _)
        _ = C₁ * (t ^ α * |Real.log t|) := by ring
    have hy_le_div : |y| ≤ C₁ / α := by
      calc |y| ≤ C₁ * (t ^ α * |Real.log t|) := hy_abs
        _ ≤ C₁ * (1 / α) :=
          mul_le_mul_of_nonneg_left (rpow_mul_abs_log_le_inv hα0 ht_pos ht_le_one) hC₁.le
        _ = C₁ / α := by ring
    have hexp_abs : Real.exp |y| ≤ Epow := Real.exp_le_exp.mpr hy_le_div
    have hsub1 : |Real.exp y - 1| ≤ (C₁ * Epow) * (t ^ α * |Real.log t|) := by
      calc |Real.exp y - 1| ≤ |y| * Real.exp |y| := abs_exp_sub_one_le_mul_exp_abs y
        _ ≤ (C₁ * (t ^ α * |Real.log t|)) * Epow :=
            mul_le_mul hy_abs hexp_abs (Real.exp_pos _).le (by positivity)
        _ = (C₁ * Epow) * (t ^ α * |Real.log t|) := by ring
    have hle1 : Real.exp y ≤ 1 + Epow := by
      have hexp_y_le : Real.exp y ≤ Epow :=
        (Real.exp_le_exp.mpr (le_abs_self y)).trans hexp_abs
      linarith
    rw [hy_eq]
    exact ⟨hsub1, hle1⟩
  obtain ⟨htpow_sub, htpow_le⟩ := hpow_diff_bound
  have htpow_nonneg : 0 ≤ t ^ (α - hatAlpha (fractionalNeuronalState α A η) t) :=
    Real.rpow_nonneg ht_pos.le _
  set V : ℝ → ℝ := fractionalNeuronalState α A η
  set αHat : ℝ := hatAlpha V t
  have hrem_t : |smallTimeRemainder α A η t| ≤ KE * t ^ (2 * α) :=
    (abs_smallTimeRemainder_le hα0 hαH hH1 hA hη0 hη ⟨ht_pos.le, ht_le_one⟩).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [KE]; linarith) (Real.rpow_nonneg ht_pos.le _))
  have halg : hatA V t - A =
      ((Real.Gamma (1 + αHat) / Real.Gamma (1 + α) - 1) * t ^ (α - αHat)) * A +
        (t ^ (α - αHat) - 1) * A +
        Real.Gamma (1 + αHat) * t ^ (-αHat) * smallTimeRemainder α A η t := by
    rw [hatA_def]
    have h1 := one_sub_fractionalNeuronalState_eq α A η t
    have hVt : V t - 1 = A * t ^ α / Real.Gamma (1 + α) + smallTimeRemainder α A η t := by
      have hneg_div : -A * t ^ α / Real.Gamma (1 + α) = -(A * t ^ α / Real.Gamma (1 + α)) := by
        ring
      dsimp only [V] at *
      linarith
    have ht_split : t ^ (-αHat) * t ^ α = t ^ (α - αHat) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    rw [hVt]
    calc Real.Gamma (1 + αHat) * t ^ (-αHat) *
            (A * t ^ α / Real.Gamma (1 + α) + smallTimeRemainder α A η t) - A
        = (Real.Gamma (1 + αHat) / Real.Gamma (1 + α)) * (t ^ (-αHat) * t ^ α) * A - A +
            Real.Gamma (1 + αHat) * t ^ (-αHat) * smallTimeRemainder α A η t := by ring
      _ = ((Real.Gamma (1 + αHat) / Real.Gamma (1 + α) - 1) * t ^ (α - αHat)) * A +
            (t ^ (α - αHat) - 1) * A +
            Real.Gamma (1 + αHat) * t ^ (-αHat) * smallTimeRemainder α A η t := by
          rw [ht_split]; ring
  have hterm1 :
      |((Real.Gamma (1 + αHat) / Real.Gamma (1 + α) - 1) * t ^ (α - αHat)) * A| ≤
        (((LΓ : ℝ) * C₁ / Real.Gamma (1 + α)) * (1 + Epow) * (-A) / Real.log 2) *
          (t ^ α * |Real.log t|) := by
    rw [abs_mul, abs_mul, abs_of_neg hA, abs_of_nonneg htpow_nonneg,
      show Real.Gamma (1 + αHat) / Real.Gamma (1 + α) - 1 =
        (Real.Gamma (1 + αHat) - Real.Gamma (1 + α)) / Real.Gamma (1 + α) by
          field_simp [hγ.ne'],
      abs_div, abs_of_pos hγ]
    have htα_le : t ^ α ≤ (t ^ α * |Real.log t|) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogt_ge (Real.rpow_nonneg ht_pos.le α)
    calc (|Real.Gamma (1 + αHat) - Real.Gamma (1 + α)| / Real.Gamma (1 + α)) *
            t ^ (α - αHat) * (-A)
        ≤ (((LΓ : ℝ) * (C₁ * t ^ α)) / Real.Gamma (1 + α)) * (1 + Epow) * (-A) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (div_le_div_of_nonneg_right hΓ_diff hγ.le) htpow_le htpow_nonneg
              (by positivity)) hnegA.le
      _ = ((LΓ : ℝ) * C₁ / Real.Gamma (1 + α)) * (1 + Epow) * (-A) * t ^ α := by ring
      _ ≤ ((LΓ : ℝ) * C₁ / Real.Gamma (1 + α)) * (1 + Epow) * (-A) *
            ((t ^ α * |Real.log t|) / Real.log 2) :=
          mul_le_mul_of_nonneg_left htα_le (by positivity)
      _ = (((LΓ : ℝ) * C₁ / Real.Gamma (1 + α)) * (1 + Epow) * (-A) / Real.log 2) *
            (t ^ α * |Real.log t|) := by ring
  have hterm2 : |(t ^ (α - αHat) - 1) * A| ≤ (C₁ * Epow) * (-A) * (t ^ α * |Real.log t|) := by
    rw [abs_mul, abs_of_neg hA]
    exact (mul_le_mul_of_nonneg_right htpow_sub hnegA.le).trans_eq (by ring)
  have hterm3 :
      |Real.Gamma (1 + αHat) * t ^ (-αHat) * smallTimeRemainder α A η t| ≤
        (MΓ * (1 + Epow) * KE / Real.log 2) * (t ^ α * |Real.log t|) := by
    have ht_split2 : t ^ (-αHat) * t ^ (2 * α) = t ^ (α - αHat) * t ^ α := by
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 1; ring
    have htα_le : t ^ α ≤ (t ^ α * |Real.log t|) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogt_ge (Real.rpow_nonneg ht_pos.le α)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    calc |Real.Gamma (1 + αHat)| * t ^ (-αHat) * |smallTimeRemainder α A η t|
        ≤ MΓ * t ^ (-αHat) * (KE * t ^ (2 * α)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hΓ_bound (Real.rpow_nonneg ht_pos.le _))
            hrem_t (abs_nonneg _) (by positivity)
      _ = MΓ * KE * (t ^ (-αHat) * t ^ (2 * α)) := by ring
      _ = MΓ * KE * (t ^ (α - αHat) * t ^ α) := by rw [ht_split2]
      _ ≤ MΓ * KE * ((1 + Epow) * ((t ^ α * |Real.log t|) / Real.log 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul htpow_le htα_le (Real.rpow_nonneg ht_pos.le α) (by positivity))
            (by positivity)
      _ = (MΓ * (1 + Epow) * KE / Real.log 2) * (t ^ α * |Real.log t|) := by ring
  rw [halg]
  calc |((Real.Gamma (1 + αHat) / Real.Gamma (1 + α) - 1) * t ^ (α - αHat)) * A +
          (t ^ (α - αHat) - 1) * A +
          Real.Gamma (1 + αHat) * t ^ (-αHat) * smallTimeRemainder α A η t|
      ≤ |((Real.Gamma (1 + αHat) / Real.Gamma (1 + α) - 1) * t ^ (α - αHat)) * A +
            (t ^ (α - αHat) - 1) * A| +
          |Real.Gamma (1 + αHat) * t ^ (-αHat) * smallTimeRemainder α A η t| := abs_add_le _ _
    _ ≤ |((Real.Gamma (1 + αHat) / Real.Gamma (1 + α) - 1) * t ^ (α - αHat)) * A| +
          |(t ^ (α - αHat) - 1) * A| +
          |Real.Gamma (1 + αHat) * t ^ (-αHat) * smallTimeRemainder α A η t| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (((LΓ : ℝ) * C₁ / Real.Gamma (1 + α)) * (1 + Epow) * (-A) / Real.log 2) *
            (t ^ α * |Real.log t|) +
          (C₁ * Epow) * (-A) * (t ^ α * |Real.log t|) +
          (MΓ * (1 + Epow) * KE / Real.log 2) * (t ^ α * |Real.log t|) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ ≤ C * (t ^ α * |Real.log t|) := by
        dsimp only [C]
        nlinarith [Real.rpow_pos_of_pos ht_pos α, abs_nonneg (Real.log t)]

/-- **Combined pathwise small-time error bounds** (Theorem 2.3):
for `0 < α < H ≤ 1`, `A < 0`, `η 0 = 0`, and `HolderOnWith Cη H η (Icc 0 1)`, there exist a common
window `t₀ > 0` and constant `C > 0` such that both $|\hat\alpha(V)(t) - \alpha| \le C t^\alpha$ and
$|\hat A(V)(t) - A| \le C t^\alpha |\log t|$ hold for all $t \in (0, t_0 / 2]$. -/
theorem exists_smallTime_consistency_pathwise {α A : ℝ} {Cη H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1) (hA : A < 0)
    (hη0 : η 0 = 0) (hη : HolderOnWith Cη H η (Icc 0 1)) :
    ∃ t₀ > 0, ∃ C > 0, ∀ t ∈ Ioc 0 (t₀ / 2),
      |hatAlpha (fractionalNeuronalState α A η) t - α| ≤ C * t ^ α ∧
        |hatA (fractionalNeuronalState α A η) t - A| ≤ C * (t ^ α * |Real.log t|) := by
  obtain ⟨t₁, ht₁, C₁, hC₁, hα⟩ := exists_smallTime_hatAlpha_sub_le hα0 hαH hH1 hA hη0 hη
  obtain ⟨t₂, ht₂, C₂, hC₂, hA_bound⟩ := exists_smallTime_hatA_sub_le hα0 hαH hH1 hA hη0 hη
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, max C₁ C₂, lt_max_of_lt_left hC₁, fun t ht ↦ ?_⟩
  refine ⟨(hα t ⟨ht.1, ht.2.trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.1.le _)),
    (hA_bound t ⟨ht.1, ht.2.trans
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (abs_nonneg _)))⟩

private lemma tendsto_rpow_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝 0) (𝓝 ((0 : ℝ) ^ α)) :=
    (Real.continuous_rpow_const hα.le).continuousAt.tendsto
  rw [Real.zero_rpow hα.ne'] at hc
  exact hc.mono_left nhdsWithin_le_nhds

/-- **Small-time convergence `hatAlpha → α` as `t → 0⁺`** for every pathwise Hölder forcing. -/
theorem tendsto_hatAlpha_nhdsWithin_zero {α A : ℝ} {Cη H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1) (hA : A < 0)
    (hη0 : η 0 = 0) (hη : HolderOnWith Cη H η (Icc 0 1)) :
    Tendsto (hatAlpha (fractionalNeuronalState α A η)) (𝓝[>] 0) (𝓝 α) := by
  obtain ⟨t₀, ht₀, C, _, hbound⟩ := exists_smallTime_hatAlpha_sub_le hα0 hαH hH1 hA hη0 hη
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun t : ℝ ↦ C * t ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul (tendsto_rpow_nhdsGT_zero hα0)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  filter_upwards [Ioo_mem_nhdsGT (half_pos ht₀)] with t ht
  rw [Real.norm_eq_abs]
  exact hbound t ⟨ht.1, ht.2.le⟩

/-- **Small-time convergence `hatA → A` as `t → 0⁺`** for every pathwise Hölder forcing. -/
theorem tendsto_hatA_nhdsWithin_zero {α A : ℝ} {Cη H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1) (hA : A < 0)
    (hη0 : η 0 = 0) (hη : HolderOnWith Cη H η (Icc 0 1)) :
    Tendsto (hatA (fractionalNeuronalState α A η)) (𝓝[>] 0) (𝓝 A) := by
  obtain ⟨t₀, ht₀, C, hC, hbound⟩ := exists_smallTime_hatA_sub_le hα0 hαH hH1 hA hη0 hη
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hα2 : 0 < α / 2 := half_pos hα0
  have hlim_half : Tendsto (fun t : ℝ ↦ (C * (1 / (α / 2))) * t ^ (α / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_const_nhds (x := C * (1 / (α / 2)))).mul (tendsto_rpow_nhdsGT_zero hα2)
  have hlim0 : Tendsto (fun t : ℝ ↦ C * (t ^ α * |Real.log t|)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlim_half
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg ht.1.le _) (abs_nonneg _))
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hsplit : t ^ α = t ^ (α / 2) * t ^ (α / 2) := by
        rw [← Real.rpow_add ht.1]; congr 1; ring
      have hsub := rpow_mul_abs_log_le_inv hα2 ht.1 ht.2.le
      calc C * (t ^ α * |Real.log t|)
          = C * (t ^ (α / 2) * (t ^ (α / 2) * |Real.log t|)) := by rw [hsplit]; ring
        _ ≤ C * (t ^ (α / 2) * (1 / (α / 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg ht.1.le _)) hC.le
        _ = (C * (1 / (α / 2))) * t ^ (α / 2) := by ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  filter_upwards [Ioo_mem_nhdsGT (half_pos ht₀)] with t ht
  rw [Real.norm_eq_abs]
  exact hbound t ⟨ht.1, ht.2.le⟩

/-! ### 3. Almost-Sure Small-Time Consistency and fBm Realization -/

/-- **Almost-sure small-time parameter consistency** (Theorem 2.3): if `0 < α < H ≤ 1`, `A < 0`,
and `η : Ω → ℝ → ℝ` has `P`-almost surely `H`-Hölder sample paths on `[0, 1]` with `η ω 0 = 0`,
then for `P`-almost every `ω` there exist a random window `t₀(ω) > 0` and constant `C(ω) > 0` such
that $|\hat\alpha(V_\omega)(t) - \alpha| \le C(\omega) t^\alpha$ and
$|\hat A(V_\omega)(t) - A| \le C(\omega) t^\alpha |\log t|$ on $(0, t_0(\omega) / 2]$, and
$\hat\alpha(V_\omega)(t) \to \alpha$, $\hat A(V_\omega)(t) \to A$ as $t \to 0^+$. -/
theorem ae_smallTime_consistency {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α A : ℝ} {H : ℝ≥0} {η : Ω → ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1) (hA : A < 0)
    (hη_ae : ∀ᵐ ω ∂P, η ω 0 = 0 ∧ MemHolderOn H (η ω) (Icc 0 1)) :
    ∀ᵐ ω ∂P,
      (∃ t₀ > 0, ∃ C > 0, ∀ t ∈ Ioc 0 (t₀ / 2),
        |hatAlpha (fractionalNeuronalState α A (η ω)) t - α| ≤ C * t ^ α ∧
          |hatA (fractionalNeuronalState α A (η ω)) t - A| ≤ C * (t ^ α * |Real.log t|)) ∧
      Tendsto (hatAlpha (fractionalNeuronalState α A (η ω))) (𝓝[>] 0) (𝓝 α) ∧
      Tendsto (hatA (fractionalNeuronalState α A (η ω))) (𝓝[>] 0) (𝓝 A) := by
  filter_upwards [hη_ae] with ω ⟨hη0, Cη, hη⟩
  exact ⟨exists_smallTime_consistency_pathwise hα0 hαH hH1 hA hη0 hη,
    tendsto_hatAlpha_nhdsWithin_zero hα0 hαH hH1 hA hη0 hη,
    tendsto_hatA_nhdsWithin_zero hα0 hαH hH1 hA hη0 hη⟩

/-- **Small-time parameter consistency on the canonical fractional-Brownian neuronal model**:
for `0 < α < H < H₀ ≤ 1`, `A < 0`, and `Θ, b, σ ∈ ℝ`, exhibits a probability space `(Ω, P)` and
an fBm `G` such that for every sample path `ω`, `hatAlpha` and `hatA` satisfy the small-time
`O(t^α)` and `O(t^α |log t|)` error bounds and converge to `(α, A)` as `t → 0⁺`. -/
theorem fbm_smallTime_consistency {α H₀ A : ℝ} {H : ℝ≥0}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hHH₀ : (H : ℝ) < H₀) (hH₀1 : H₀ ≤ 1) (hA : A < 0)
    (Θ b σ : ℝ) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (G : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion H₀ G P ∧
      ∀ ω,
        (∃ t₀ > 0, ∃ C > 0, ∀ t ∈ Ioc 0 (t₀ / 2),
          |hatAlpha (fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω)) t - α| ≤
              C * t ^ α ∧
            |hatA (fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω)) t - A| ≤
              C * (t ^ α * |Real.log t|)) ∧
        Tendsto (hatAlpha (fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω)))
          (𝓝[>] 0) (𝓝 α) ∧
        Tendsto (hatA (fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω)))
          (𝓝[>] 0) (𝓝 A) := by
  have hH1 : (H : ℝ) ≤ 1 := hHH₀.le.trans hH₀1
  obtain ⟨P, hP, G, ⟨hG_fbm, _, _⟩, _, ⟨hη_hold, _⟩, _⟩ :=
    exists_fbm_fractionalNeuronalSystem hα0 hαH hHH₀ hH₀1 hA Θ b σ
  refine ⟨P, hP, G, hG_fbm, fun ω ↦ ?_⟩
  obtain ⟨Cη, hη⟩ := hη_hold ω 1
  have hη0 := fractionalNeuronalNoiseReal_zero Θ b σ G ω
  exact ⟨exists_smallTime_consistency_pathwise hα0 hαH hH1 hA hη0 hη,
    tendsto_hatAlpha_nhdsWithin_zero hα0 hαH hH1 hA hη0 hη,
    tendsto_hatA_nhdsWithin_zero hα0 hαH hH1 hA hη0 hη⟩

/-- **Endpoint failure at `t = 0` for the literal `[0, 1]` formulation of Theorem 2.3**:
since `V 0 = 1`, `hatAlpha V 0 = 0` and `hatA V 0 = 0`, so neither `|hatAlpha V t - α| ≤ C t ^ α`
nor `|hatA V t - A| ≤ C t ^ α |log t|` can hold at `t = 0` for any `α > 0`, `A < 0`, and `C : ℝ`.
-/
theorem consistency_at_zero_counterexample {α A : ℝ} (hα : 0 < α) (hA : A < 0) (η : ℝ → ℝ)
    (C : ℝ) :
    ¬ (|hatAlpha (fractionalNeuronalState α A η) 0 - α| ≤ C * (0 : ℝ) ^ α) ∧
      ¬ (|hatA (fractionalNeuronalState α A η) 0 - A| ≤
        C * ((0 : ℝ) ^ α * |Real.log (0 : ℝ)|)) := by
  have hV0 : fractionalNeuronalState α A η 0 = 1 := fractionalNeuronalState_zero α A η
  rw [hatAlpha_at_zero hV0, hatA_at_zero hV0, Real.zero_rpow hα.ne']
  simp only [zero_sub, abs_neg, mul_zero, zero_mul, not_le]
  exact ⟨abs_pos.mpr hα.ne', abs_pos.mpr hA.ne⟩

end Papers.arxiv_2606_09328
