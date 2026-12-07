module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On the exact decoding
   error probability exponent of the random coding on BSC", arXiv:2605.19991 (v1),
   https://arxiv.org/abs/2605.19991. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19991.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Analytic Bounds and Variational Proofs for BSC Random Coding Exponents

This module establishes the analytic inequalities, critical-rate orderings, algebraic identities,
and variational optimization results for the binary symmetric channel $\mathrm{BSC}(p)$ with
$0 < p < 1/2$.

## Main declarations

* `bZero_pos`, `bZero_lt_half`, `p_lt_bZero`: strict ordering $p < b_0(p) < 1/2$.
* `rCr_pos`, `rCr_lt_bscCapacity`, `rCr_lt_rCrit`: critical-rate bounds $0 < R_{\mathrm{cr}}(p) <
  C(p)$ and the corrected ordering $R_{\mathrm{cr}}(p) < R_{\mathrm{crit}}(p)$.
* `rZero_le_half`, `deltaOfRate_le_rZero`: threshold ordering $\delta_R \leq r_0(p, R) \leq 1/2$
  for all $0 \leq R \leq C(p)$.
* `fOne_self_eq_zero`, `fOne_strictMonoOn`, `fOne_strictAntiOn`, `fOne_lt_zero_of_ne`,
  `fOne_deltaOfRate_eq_neg_spherePackingExponent`: unimodality and sphere-packing identity for
  $f_1(p, b)$.
* `binEntropy_bZero_eq`, `fOne_bZero_eq`, `fTwo_rZero_eq`, `fTwo_bZero_eq`: algebraic evaluations
  at $b_0(p)$ and $r_0(p, R)$.
* `randomCodingExponentBranch2_rCr_eq_spherePackingExponent`, `continuousOn_randomCodingExponent`,
  `randomCodingExponent_nonneg`, `randomCodingExponent_pos`: continuity and positivity of
  $E_r(p, R)$ on $[0, C(p)]$.
* `fTwo_le_neg_randomCodingExponent`, `exists_fTwo_eq_neg_randomCodingExponent`: exact variational
  maximization $\max_{b \in [0, 1]} f_2(p, R, b) = -E_r(p, R)$.

## Source correspondence

* `rCr_lt_rCrit`: Section I, repair of Eq. (6) (`RandomCod5e.tex:116`, `arXiv:2605.19991v1`).
* `deltaOfRate_le_rZero`, `rZero_le_half`: Section II, repair of Eq. (33) (`RandomCod5e.tex:479`).
* `fOne_self_eq_zero`, `fOne_strictMonoOn`, `fOne_strictAntiOn`, `fOne_lt_zero_of_ne`,
  `fOne_deltaOfRate_eq_neg_spherePackingExponent`: Section II, Eqs. (24)–(25).
* `binEntropy_bZero_eq`, `fOne_bZero_eq`, `fTwo_rZero_eq`, `fTwo_bZero_eq`,
  `fTwo_le_neg_randomCodingExponent`: Section II, Eqs. (27)–(38).
-/

public section

namespace Papers.arxiv_2605_19991

open Real Set

/-! ### Critical Rate Bounds and Ordering -/

/-- Gallager's critical parameter $b_0(p)$ is strictly positive for $0 < p < 1/2$. -/
theorem bZero_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < bZero p := by
  rw [bZero_def]
  have h1p : 0 < 1 - p := by linarith
  positivity

/-- Gallager's critical parameter $b_0(p)$ satisfies $p < b_0(p)$ for $0 < p < 1/2$. -/
theorem p_lt_bZero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : p < bZero p := by
  rw [bZero_def]
  have h1p : 0 < 1 - p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsq : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h1p
  have hden : 0 < Real.sqrt (1 - p) + Real.sqrt p := by linarith
  rw [lt_div_iff₀ hden]
  have hlt_sqrt : Real.sqrt p < Real.sqrt (1 - p) := Real.sqrt_lt_sqrt hp0.le (by linarith)
  have hsq_p : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  calc
    p * (Real.sqrt (1 - p) + Real.sqrt p)
      = (Real.sqrt p * Real.sqrt p) * (Real.sqrt (1 - p) + Real.sqrt p) := by rw [hsq_p]
    _ = Real.sqrt p * (Real.sqrt (1 - p) * Real.sqrt p + Real.sqrt p * Real.sqrt p) := by ring
    _ < Real.sqrt p * (Real.sqrt (1 - p) * Real.sqrt (1 - p) + Real.sqrt p * Real.sqrt p) := by
        gcongr
    _ = Real.sqrt p * 1 := by
        rw [Real.mul_self_sqrt h1p.le, hsq_p]; ring
    _ = Real.sqrt p := mul_one _

/-- Gallager's critical parameter $b_0(p)$ is strictly less than $1/2$ for $0 < p < 1/2$. -/
theorem bZero_lt_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : bZero p < 1 / 2 := by
  rw [bZero_def]
  have h1p : 0 < 1 - p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsq : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h1p
  have hden : 0 < Real.sqrt (1 - p) + Real.sqrt p := by linarith
  rw [div_lt_div_iff₀ hden (by norm_num)]
  have hlt_sqrt : Real.sqrt p < Real.sqrt (1 - p) := Real.sqrt_lt_sqrt hp0.le (by linarith)
  linarith

/-- The traditional critical rate $R_{\mathrm{cr}}(p)$ is strictly positive for $0 < p < 1/2$. -/
theorem rCr_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < rCr p := by
  rw [rCr_def, sub_pos]
  exact binEntropy_lt_log_two.mpr (by linarith [bZero_lt_half hp0 hp1])

/-- The traditional critical rate $R_{\mathrm{cr}}(p)$ is strictly less than the Shannon capacity
$C(p)$ for $0 < p < 1/2$. -/
theorem rCr_lt_bscCapacity {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    rCr p < bscCapacity p := by
  rw [rCr_def, bscCapacity_def]
  have hb0 : bZero p ∈ Icc (0 : ℝ) 2⁻¹ :=
    ⟨(bZero_pos hp0 hp1).le, by linarith [bZero_lt_half hp0 hp1]⟩
  have hp_mem : p ∈ Icc (0 : ℝ) 2⁻¹ := ⟨hp0.le, by linarith⟩
  have hlt : binEntropy p < binEntropy (bZero p) :=
    binEntropy_strictMonoOn hp_mem hb0 (p_lt_bZero hp0 hp1)
  linarith

/-- Auxiliary helper function $\phi(t) = \ln 2 - \ln(t + 1) + \frac{\ln t}{t + 1}$ used to
compare $R_{\mathrm{cr}}(p)$ and $R_{\mathrm{crit}}(p)$ at $t = \sqrt{(1 - p)/p} > 1$. -/
private noncomputable def criticalRateDiffAux (t : ℝ) : ℝ :=
  Real.log 2 - Real.log (t + 1) + Real.log t / (t + 1)

private lemma criticalRateDiffAux_one : criticalRateDiffAux 1 = 0 := by
  norm_num [criticalRateDiffAux]

private lemma criticalRateDiffAux_strictAntiOn :
    StrictAntiOn criticalRateDiffAux (Ici (1 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 1)
  · intro t ht
    have ht1 : (1 : ℝ) ≤ t := ht
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t + 1 := by linarith
    unfold criticalRateDiffAux
    fun_prop (disch := positivity)
  · intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t + 1 := by linarith
    have hd1 : HasDerivAt (fun x ↦ Real.log 2 - Real.log (x + 1)) (-(1 / (t + 1))) t := by
      simpa using (((hasDerivAt_id t).add_const (1 : ℝ)).log ht1_pos.ne').const_sub (Real.log 2)
    have hd2 : HasDerivAt (fun x ↦ Real.log x / (x + 1))
        ((t⁻¹ * (t + 1) - Real.log t * 1) / (t + 1) ^ 2) t :=
      (hasDerivAt_log ht_pos.ne').div ((hasDerivAt_id t).add_const (1 : ℝ)) ht1_pos.ne'
    have hderiv : deriv criticalRateDiffAux t = (t⁻¹ - t - Real.log t) / (t + 1) ^ 2 := by
      have h0 : deriv criticalRateDiffAux t =
          -(1 / (t + 1)) + (t⁻¹ * (t + 1) - Real.log t * 1) / (t + 1) ^ 2 :=
        (hd1.add hd2).deriv
      rw [h0]
      field_simp [ht_pos.ne', ht1_pos.ne']
      ring
    rw [hderiv]
    apply div_neg_of_neg_of_pos
    · have hinv : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
      have hlog : 0 < Real.log t := Real.log_pos ht
      linarith
    · positivity

/-- For every $0 < p < 1/2$, the traditional critical rate $R_{\mathrm{cr}}(p)$ is strictly
smaller than $R_{\mathrm{crit}}(p)$. -/
theorem rCr_lt_rCrit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : rCr p < rCrit p := by
  have h1p : 0 < 1 - p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsq : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h1p
  set t : ℝ := Real.sqrt ((1 - p) / p)
  have ht_gt_one : 1 < t := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by rw [one_lt_div hp0]; linarith)
  have ht_pos : 0 < t := by linarith
  have ht1_pos : 0 < t + 1 := by linarith
  have ht_eq : t = Real.sqrt (1 - p) / Real.sqrt p := Real.sqrt_div h1p.le p
  have hsq_eq : Real.sqrt (1 - p) = t * Real.sqrt p := by
    rw [ht_eq, div_mul_cancel₀ _ hsp.ne']
  have hb0_eq : bZero p = (t + 1)⁻¹ := by
    rw [bZero_def, hsq_eq]
    have : t * Real.sqrt p + Real.sqrt p = Real.sqrt p * (t + 1) := by ring
    rw [this, div_mul_eq_div_div, div_self hsp.ne', one_div]
  have h1mb0_eq : 1 - bZero p = t / (t + 1) := by
    rw [hb0_eq]
    field_simp [ht1_pos.ne']
    ring
  have hbin_eq : binEntropy (bZero p) = Real.log (t + 1) - t * Real.log t / (t + 1) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    rw [h1mb0_eq, hb0_eq, Real.log_inv, Real.log_div ht_pos.ne' ht1_pos.ne']
    field_simp [ht1_pos.ne']
    ring
  have hlog_ratio : Real.log ((1 - p) / p) = 2 * Real.log t := by
    have ht_sq : t ^ 2 = (1 - p) / p := Real.sq_sqrt (div_nonneg h1p.le hp0.le)
    rw [← ht_sq, Real.log_pow]
    norm_num
  have hrCrit_eq : rCrit p = (t - 1) / (t + 1) * Real.log t := by
    rw [rCrit_def, hsq_eq, hlog_ratio]
    have hnum : t * Real.sqrt p - Real.sqrt p = Real.sqrt p * (t - 1) := by ring
    have hden : 2 * (t * Real.sqrt p + Real.sqrt p) = Real.sqrt p * (2 * (t + 1)) := by ring
    rw [hnum, hden]
    field_simp [hsp.ne', ht1_pos.ne']
  have hdiff : rCr p - rCrit p = criticalRateDiffAux t := by
    rw [rCr_def, hbin_eq, hrCrit_eq, criticalRateDiffAux]
    field_simp [ht1_pos.ne']
    ring
  have haux_neg : criticalRateDiffAux t < 0 := by
    rw [← criticalRateDiffAux_one]
    exact criticalRateDiffAux_strictAntiOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht_gt_one.le) ht_gt_one
  linarith

/-! ### Threshold Ordering $\delta_R \leq r_0(p, R) \leq 1/2$ -/

/-- For $0 < p < 1/2$ and $0 \leq R$, the threshold $r_0(p, R)$ satisfies $r_0(p, R) \leq 1/2$. -/
theorem rZero_le_half {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hR0 : 0 ≤ R) :
    rZero p R ≤ 1 / 2 := by
  rw [rZero_def]
  have h1p : 0 < 1 - p := by linarith
  have hlog_neg : Real.log (p / (1 - p)) < 0 :=
    Real.log_neg (div_pos hp0 h1p) ((div_lt_one h1p).mpr (by linarith))
  have hdiv_nonpos : R / Real.log (p / (1 - p)) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos hR0 hlog_neg.le
  linarith

/-- For $0 < p < 1/2$ and $0 < R$, the threshold $r_0(p, R)$ satisfies $r_0(p, R) < 1/2$. -/
theorem rZero_lt_half {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hR0 : 0 < R) :
    rZero p R < 1 / 2 := by
  rw [rZero_def]
  have h1p : 0 < 1 - p := by linarith
  have hlog_neg : Real.log (p / (1 - p)) < 0 :=
    Real.log_neg (div_pos hp0 h1p) ((div_lt_one h1p).mpr (by linarith))
  have hdiv_neg : R / Real.log (p / (1 - p)) < 0 := div_neg_of_pos_of_neg hR0 hlog_neg
  linarith

/-- For $0 < p < 1/2$ and $0 \leq R$, $r_0(p, R) = 1/2$ if and only if $R = 0$. -/
theorem rZero_eq_half_iff {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hR0 : 0 ≤ R) :
    rZero p R = 1 / 2 ↔ R = 0 := by
  refine ⟨fun heq ↦ ?_, fun hR ↦ by rw [hR, rZero_def, zero_div, add_zero]⟩
  by_contra hne
  exact (rZero_lt_half hp0 hp1 (lt_of_le_of_ne hR0 (Ne.symm hne))).ne heq

private noncomputable def thresholdGapAux (p δ : ℝ) : ℝ :=
  δ - 1 / 2 + (Real.log 2 - binEntropy δ) / Real.log ((1 - p) / p)

private lemma thresholdGapAux_half (p : ℝ) : thresholdGapAux p (1 / 2) = 0 := by
  rw [thresholdGapAux, one_div, binEntropy_two_inv]
  simp

private lemma thresholdGapAux_strictMonoOn {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictMonoOn (thresholdGapAux p) (Icc p (1 / 2)) := by
  have h1p : 0 < 1 - p := by linarith
  have hlog_pos : 0 < Real.log ((1 - p) / p) :=
    Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  apply strictMonoOn_of_deriv_pos (convex_Icc p (1 / 2))
  · unfold thresholdGapAux
    fun_prop
  · intro δ hδ
    rw [interior_Icc, mem_Ioo] at hδ
    have hδ0 : 0 < δ := by linarith
    have hδ1 : 0 < 1 - δ := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 δ :=
      (hasDerivAt_id δ).sub_const (1 / 2 : ℝ)
    have hd2 : HasDerivAt (fun x ↦ (Real.log 2 - binEntropy x) / Real.log ((1 - p) / p))
        (-(Real.log (1 - δ) - Real.log δ) / Real.log ((1 - p) / p)) δ :=
      ((hasDerivAt_binEntropy hδ0.ne' (by linarith)).const_sub (Real.log 2)).div_const _
    have hderiv : deriv (thresholdGapAux p) δ =
        1 - (Real.log (1 - δ) - Real.log δ) / Real.log ((1 - p) / p) := by
      have h0 : deriv (thresholdGapAux p) δ =
          1 + -(Real.log (1 - δ) - Real.log δ) / Real.log ((1 - p) / p) :=
        (hd1.add hd2).deriv
      rw [h0]
      ring
    rw [hderiv, sub_pos, div_lt_one hlog_pos, ← Real.log_div hδ1.ne' hδ0.ne']
    apply Real.log_lt_log (div_pos hδ1 hδ0)
    rw [div_lt_div_iff₀ hδ0 hp0]
    nlinarith

/-- For every $0 < p < 1/2$ and $0 \leq R \leq C(p)$, the inverse-entropy parameter $\delta_R$
satisfies $\delta_R \leq r_0(p, R)$. -/
theorem deltaOfRate_le_rZero {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) : deltaOfRate p R ≤ rZero p R := by
  have h1p : 0 < 1 - p := by linarith
  have hlog_pos : 0 < Real.log ((1 - p) / p) :=
    Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  have hlog_inv : Real.log (p / (1 - p)) = -Real.log ((1 - p) / p) := by
    rw [Real.log_div hp0.ne' h1p.ne', Real.log_div h1p.ne' hp0.ne']
    ring
  obtain ⟨hδ_mem, hδ_eq⟩ := deltaOfRate_spec hp0.le hp1.le hR0 hRC
  have hgap_eq : thresholdGapAux p (deltaOfRate p R) = deltaOfRate p R - rZero p R := by
    rw [thresholdGapAux, hδ_eq, rZero_def, hlog_inv, div_neg]
    ring
  have hgap_nonpos : thresholdGapAux p (deltaOfRate p R) ≤ 0 := by
    rw [← thresholdGapAux_half p]
    exact (thresholdGapAux_strictMonoOn hp0 hp1).monotoneOn hδ_mem
      ⟨hp1.le, le_rfl⟩ hδ_mem.2
  linarith

/-! ### Properties of $f_1(p, b)$ -/

/-- At $b = p$, $f_1(p, p) = 0$ for all $0 < p < 1$. -/
@[simp]
theorem fOne_self_eq_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : fOne p p = 0 := by
  have h1p : 0 < 1 - p := by linarith
  rw [fOne_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  rw [Real.log_div hp0.ne' h1p.ne']
  ring

private lemma hasDerivAt_fOne {p b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fOne p) (Real.log (1 - b) - Real.log b + Real.log (p / (1 - p))) b := by
  have h1 : HasDerivAt (fun x ↦ Real.log (1 - p) + binEntropy x + x * Real.log (p / (1 - p)))
      (Real.log (1 - b) - Real.log b + 1 * Real.log (p / (1 - p))) b :=
    ((hasDerivAt_binEntropy hb0.ne' hb1.ne).const_add (Real.log (1 - p))).add
      ((hasDerivAt_id b).mul_const (Real.log (p / (1 - p))))
  rw [one_mul] at h1
  rwa [show fOne p = fun x ↦ Real.log (1 - p) + binEntropy x + x * Real.log (p / (1 - p)) from
    funext (fOne_def p)]

/-- On $[0, p]$, $b \mapsto f_1(p, b)$ is strictly increasing for $0 < p < 1$. -/
theorem fOne_strictMonoOn {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (fOne p) (Icc 0 p) := by
  have h1p : 0 < 1 - p := by linarith
  have hlog_neg : Real.log p - Real.log (1 - p) = -Real.log ((1 - p) / p) := by
    rw [Real.log_div h1p.ne' hp0.ne']
    ring
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 p)
  · rw [show fOne p = fun b ↦ Real.log (1 - p) + binEntropy b + b * Real.log (p / (1 - p))
      from funext (fOne_def p)]
    fun_prop
  · intro b hb
    rw [interior_Icc, mem_Ioo] at hb
    have hb1 : b < 1 := by linarith
    rw [(hasDerivAt_fOne hb.1 hb1).deriv, Real.log_div hp0.ne' h1p.ne',
      ← Real.log_div (by linarith) hb.1.ne', hlog_neg, ← sub_eq_add_neg, sub_pos]
    apply Real.log_lt_log (div_pos h1p hp0)
    rw [div_lt_div_iff₀ hp0 hb.1]
    nlinarith [hb.2]

/-- On $[p, 1]$, $b \mapsto f_1(p, b)$ is strictly decreasing for $0 < p < 1$. -/
theorem fOne_strictAntiOn {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAntiOn (fOne p) (Icc p 1) := by
  have h1p : 0 < 1 - p := by linarith
  have hlog_neg : Real.log p - Real.log (1 - p) = -Real.log ((1 - p) / p) := by
    rw [Real.log_div h1p.ne' hp0.ne']
    ring
  apply strictAntiOn_of_deriv_neg (convex_Icc p 1)
  · rw [show fOne p = fun b ↦ Real.log (1 - p) + binEntropy b + b * Real.log (p / (1 - p))
      from funext (fOne_def p)]
    fun_prop
  · intro b hb
    rw [interior_Icc, mem_Ioo] at hb
    have hb0 : 0 < b := by linarith
    rw [(hasDerivAt_fOne hb0 hb.2).deriv, Real.log_div hp0.ne' h1p.ne',
      ← Real.log_div (by linarith) hb0.ne', hlog_neg, ← sub_eq_add_neg, sub_neg]
    apply Real.log_lt_log (div_pos (by linarith) hb0)
    rw [div_lt_div_iff₀ hb0 hp0]
    nlinarith [hb.1]

/-- For $0 < p < 1$ and $b \in [0, 1]$ with $b \neq p$, $f_1(p, b) < 0$. -/
theorem fOne_lt_zero_of_ne {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hbp : b ≠ p) : fOne p b < 0 := by
  rcases hbp.lt_or_gt with hlt | hgt
  · rw [← fOne_self_eq_zero hp0 hp1]
    exact fOne_strictMonoOn hp0 hp1 ⟨hb.1, hlt.le⟩ ⟨hp0.le, le_rfl⟩ hlt
  · rw [← fOne_self_eq_zero hp0 hp1]
    exact fOne_strictAntiOn hp0 hp1 ⟨le_rfl, hp1.le⟩ ⟨hgt.le, hb.2⟩ hgt

/-- For $0 < p < 1$ and $b \in [0, 1]$, $f_1(p, b) \leq 0$. -/
theorem fOne_nonpos {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    fOne p b ≤ 0 := by
  rcases eq_or_ne b p with rfl | hne
  · exact (fOne_self_eq_zero hp0 hp1).le
  · exact (fOne_lt_zero_of_ne hp0 hp1 hb hne).le

/-- KL-divergence identity: for $0 < p < 1$ and $0 < \delta < 1$,
$f_1(p, \delta) = -(\delta \ln(\delta / p) + (1 - \delta)\ln((1 - \delta)/(1 - p)))$. -/
theorem fOne_eq_neg_kl {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    fOne p δ = -(δ * Real.log (δ / p) + (1 - δ) * Real.log ((1 - δ) / (1 - p))) := by
  have h1p : 0 < 1 - p := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  rw [fOne_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  rw [Real.log_div hp0.ne' h1p.ne', Real.log_div hδ0.ne' hp0.ne', Real.log_div h1δ.ne' h1p.ne']
  ring

/-- At $\delta = \delta_R$, $f_1(p, \delta_R) = -E_{\mathrm{sp}}(p, R)$ for $0 < p \leq 1/2$ and
$0 \leq R \leq C(p)$. -/
theorem fOne_deltaOfRate_eq_neg_spherePackingExponent {p R : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) :
    fOne p (deltaOfRate p R) = -spherePackingExponent p R := by
  obtain ⟨hδ_mem, _⟩ := deltaOfRate_spec hp0.le hp1 hR0 hRC
  rw [spherePackingExponent_def,
    fOne_eq_neg_kl hp0 (by linarith) (by linarith [hδ_mem.1]) (by linarith [hδ_mem.2])]

/-! ### Algebraic Identities and Variational Optimization of $f_2(p, R, b)$ -/

/-- Closed-form binary entropy at Gallager's critical parameter $b_0(p)$. -/
theorem binEntropy_bZero_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEntropy (bZero p) =
      Real.log (Real.sqrt (1 - p) + Real.sqrt p) -
        (Real.sqrt p * Real.log p + Real.sqrt (1 - p) * Real.log (1 - p)) /
          (2 * (Real.sqrt (1 - p) + Real.sqrt p)) := by
  have h1p : 0 < 1 - p := by linarith
  have hlog_p : Real.log p = 2 * Real.log (Real.sqrt p) := by
    rw [← Real.sq_sqrt hp0.le, Real.log_pow]
    norm_num
  have hlog_1p : Real.log (1 - p) = 2 * Real.log (Real.sqrt (1 - p)) := by
    rw [← Real.sq_sqrt h1p.le, Real.log_pow]
    norm_num
  set s : ℝ := Real.sqrt p
  set c : ℝ := Real.sqrt (1 - p)
  set d : ℝ := c + s
  have hs : 0 < s := Real.sqrt_pos.mpr hp0
  have hc : 0 < c := Real.sqrt_pos.mpr h1p
  have hd : 0 < d := by linarith
  have hb0 : bZero p = s / d := by rw [bZero_def]
  have h1mb0 : 1 - bZero p = c / d := by
    rw [hb0]
    field_simp [hd.ne']
    ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  rw [h1mb0, hb0, Real.log_div hs.ne' hd.ne', Real.log_div hc.ne' hd.ne', hlog_p, hlog_1p]
  field_simp [hd.ne']
  ring

/-- Closed-form value of $f_1(p, b_0(p))$ for $0 < p < 1$. -/
theorem fOne_bZero_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    fOne p (bZero p) =
      Real.log (Real.sqrt (1 - p) + Real.sqrt p) +
        (Real.sqrt p * Real.log p + Real.sqrt (1 - p) * Real.log (1 - p)) /
          (2 * (Real.sqrt (1 - p) + Real.sqrt p)) := by
  have h1p : 0 < 1 - p := by linarith
  have hd : 0 < Real.sqrt (1 - p) + Real.sqrt p := by
    have := Real.sqrt_pos.mpr hp0
    have := Real.sqrt_pos.mpr h1p
    linarith
  rw [fOne_def, binEntropy_bZero_eq hp0 hp1, bZero_def, Real.log_div hp0.ne' h1p.ne']
  field_simp [hd.ne']
  ring

/-- Fundamental sum identity $f_1(p, b_0(p)) + h(b_0(p)) = 2 \ln(\sqrt{1 - p} + \sqrt{p})$. -/
theorem fOne_bZero_add_binEntropy_bZero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    fOne p (bZero p) + binEntropy (bZero p) =
      2 * Real.log (Real.sqrt (1 - p) + Real.sqrt p) := by
  rw [fOne_bZero_eq hp0 hp1, binEntropy_bZero_eq hp0 hp1]
  ring

/-- Value of $f_2(p, R, r_0(p, R))$ for $0 < p < 1/2$ and $0 \leq R \leq C(p)$. -/
theorem fTwo_rZero_eq {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) :
    fTwo p R (rZero p R) =
      R + binEntropy (rZero p R) + Real.log (Real.sqrt (p * (1 - p))) := by
  have h1p : 0 < 1 - p := by linarith
  obtain ⟨hδ_mem, _⟩ := deltaOfRate_spec hp0.le hp1.le hR0 hRC
  have hδ_le_r0 : deltaOfRate p R ≤ rZero p R := deltaOfRate_le_rZero hp0 hp1 hR0 hRC
  have hr0_le_half : rZero p R ≤ 1 / 2 := rZero_le_half hp0 hp1 hR0
  have hbin_le : binEntropy (deltaOfRate p R) ≤ binEntropy (rZero p R) :=
    binEntropy_strictMonoOn.monotoneOn
      ⟨by linarith [hδ_mem.1], by linarith [hδ_mem.2]⟩
      ⟨by linarith [hδ_mem.1], by linarith⟩ hδ_le_r0
  have hlog_ratio : Real.log (p / (1 - p)) ≠ 0 :=
    (Real.log_neg (div_pos hp0 h1p) ((div_lt_one h1p).mpr (by linarith))).ne
  rw [fTwo_def, max_eq_left (sub_nonpos.mpr hbin_le), neg_zero, zero_add, fOne_def, rZero_def,
    add_mul, div_mul_cancel₀ _ hlog_ratio, Real.log_div hp0.ne' h1p.ne',
    Real.log_sqrt (mul_nonneg hp0.le h1p.le), Real.log_mul hp0.ne' h1p.ne']
  ring

/-- On $[r_0(p, R), 1]$, $f_2(p, R, b)$ is bounded above by $f_2(p, R, r_0(p, R))$. -/
theorem fTwo_le_fTwo_rZero {p R b : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) (hb : b ∈ Icc (rZero p R) 1) :
    fTwo p R b ≤ fTwo p R (rZero p R) := by
  obtain ⟨hδ_mem, _⟩ := deltaOfRate_spec hp0.le hp1.le hR0 hRC
  have hδ_le_r0 : deltaOfRate p R ≤ rZero p R := deltaOfRate_le_rZero hp0 hp1 hR0 hRC
  have hr0_le_half : rZero p R ≤ 1 / 2 := rZero_le_half hp0 hp1 hR0
  have hbin_le : binEntropy (deltaOfRate p R) ≤ binEntropy (rZero p R) :=
    binEntropy_strictMonoOn.monotoneOn
      ⟨by linarith [hδ_mem.1], by linarith [hδ_mem.2]⟩
      ⟨by linarith [hδ_mem.1], by linarith⟩ hδ_le_r0
  have hr0_f2 : fTwo p R (rZero p R) = fOne p (rZero p R) := by
    rw [fTwo_def, max_eq_left (sub_nonpos.mpr hbin_le), neg_zero, zero_add]
  have hf2_le_f1 : fTwo p R b ≤ fOne p b := by
    rw [fTwo_def]
    linarith [le_max_left (0 : ℝ) (binEntropy (deltaOfRate p R) - binEntropy b)]
  have hf1_le : fOne p b ≤ fOne p (rZero p R) :=
    (fOne_strictAntiOn hp0 (by linarith)).antitoneOn
      ⟨by linarith [hδ_mem.1], by linarith⟩
      ⟨by linarith [hδ_mem.1, hb.1], hb.2⟩ hb.1
  linarith

/-- At $R = R_{\mathrm{cr}}(p)$, $\delta_{R_{\mathrm{cr}}(p)} = b_0(p)$. -/
theorem deltaOfRate_rCr {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    deltaOfRate p (rCr p) = bZero p := by
  apply deltaOfRate_eq_of_mem_Icc hp0.le hp1.le (rCr_pos hp0 hp1).le
    (rCr_lt_bscCapacity hp0 hp1).le
  · exact ⟨(p_lt_bZero hp0 hp1).le, (bZero_lt_half hp0 hp1).le⟩
  · rw [rCr_def]

/-- At $b = b_0(p)$ and $0 \leq R \leq R_{\mathrm{cr}}(p)$,
$f_2(p, R, b_0(p)) = -(\ln 2 - 2\ln(\sqrt{1 - p} + \sqrt{p}) - R)$. -/
theorem fTwo_bZero_eq {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hRcr : R ≤ rCr p) :
    fTwo p R (bZero p) = -randomCodingExponentBranch2 p R := by
  have hRC : R ≤ bscCapacity p := le_trans hRcr (rCr_lt_bscCapacity hp0 hp1).le
  obtain ⟨_, hδ_eq⟩ := deltaOfRate_spec hp0.le hp1.le hR0 hRC
  have hbin_ge : binEntropy (bZero p) ≤ binEntropy (deltaOfRate p R) := by
    rw [rCr_def] at hRcr
    linarith
  rw [fTwo_def, max_eq_right (sub_nonneg.mpr hbin_ge), neg_sub, sub_add_eq_add_sub,
    add_comm (binEntropy (bZero p)), fOne_bZero_add_binEntropy_bZero hp0 (by linarith),
    randomCodingExponentBranch2_def]
  linarith

/-- Continuity at the critical rate $R_{\mathrm{cr}}(p)$: the two branches of
`randomCodingExponent` agree at $R = R_{\mathrm{cr}}(p)$. -/
theorem randomCodingExponentBranch2_rCr_eq_spherePackingExponent {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    randomCodingExponentBranch2 p (rCr p) = spherePackingExponent p (rCr p) := by
  have hf2 := fTwo_bZero_eq hp0 hp1 (rCr_pos hp0 hp1).le le_rfl
  have hf1 := fOne_deltaOfRate_eq_neg_spherePackingExponent hp0 hp1.le
    (rCr_pos hp0 hp1).le (rCr_lt_bscCapacity hp0 hp1).le
  rw [deltaOfRate_rCr hp0 hp1] at hf1
  rw [fTwo_def, deltaOfRate_rCr hp0 hp1, sub_self, max_self, neg_zero, zero_add] at hf2
  linarith

/-- `deltaOfRate p` is continuous on $[0, C(p)]$ for $0 < p < 1/2$. -/
theorem continuousOn_deltaOfRate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ContinuousOn (deltaOfRate p) (Icc 0 (bscCapacity p)) := by
  rw [Metric.continuousOn_iff]
  intro R₀ hR₀ ε hε
  by_contra! hcontra
  choose u hu_mem hu_dist hu_far using fun n : ℕ ↦ hcontra (1 / (n + 1 : ℝ)) (by positivity)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds R₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h1 : 1 / (n + 1 : ℝ) < δ := by
      rw [div_lt_iff₀ hn1]
      have hN' : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    exact lt_trans (hu_dist n) h1
  have hmem_Icc : ∀ n : ℕ, deltaOfRate p (u n) ∈ Icc p (1 / 2) :=
    fun n ↦ (deltaOfRate_spec hp0.le hp1.le (hu_mem n).1 (hu_mem n).2).1
  obtain ⟨δ_lim, hδ_lim_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hmem_Icc
  have hbin_eq : Real.log 2 - binEntropy δ_lim = R₀ := by
    have h1 : Filter.Tendsto (fun k ↦ Real.log 2 - binEntropy (deltaOfRate p (u (φ k))))
        Filter.atTop (nhds (Real.log 2 - binEntropy δ_lim)) :=
      (continuous_const.sub binEntropy_continuous).tendsto δ_lim |>.comp hφ_lim
    have h2 : Filter.Tendsto (fun k ↦ Real.log 2 - binEntropy (deltaOfRate p (u (φ k))))
        Filter.atTop (nhds R₀) := by
      have heq : (fun k ↦ Real.log 2 - binEntropy (deltaOfRate p (u (φ k)))) = u ∘ φ := by
        ext k
        exact (deltaOfRate_spec hp0.le hp1.le (hu_mem (φ k)).1 (hu_mem (φ k)).2).2
      rw [heq]
      exact hu_tendsto.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hδ_eq : δ_lim = deltaOfRate p R₀ :=
    (deltaOfRate_eq_of_mem_Icc hp0.le hp1.le hR₀.1 hR₀.2 hδ_lim_mem hbin_eq).symm
  rw [hδ_eq, Metric.tendsto_atTop] at hφ_lim
  obtain ⟨K, hK⟩ := hφ_lim ε hε
  exact not_lt_of_ge (hu_far (φ K)) (hK K le_rfl)

/-- The random coding exponent $R \mapsto E_r(p, R)$ is continuous on $[0, C(p)]$ for
$0 < p < 1/2$. -/
theorem continuousOn_randomCodingExponent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ContinuousOn (randomCodingExponent p) (Icc 0 (bscCapacity p)) := by
  have h1p : 0 < 1 - p := by linarith
  have hδ_cont := continuousOn_deltaOfRate hp0 hp1
  have hsp_cont : ContinuousOn (spherePackingExponent p) (Icc 0 (bscCapacity p)) := by
    rw [show spherePackingExponent p = fun R ↦
        deltaOfRate p R * Real.log (deltaOfRate p R / p) +
          (1 - deltaOfRate p R) * Real.log ((1 - deltaOfRate p R) / (1 - p))
      from funext (spherePackingExponent_def p)]
    refine ContinuousOn.add ?_ ?_
    · refine hδ_cont.mul (Real.continuousOn_log.comp (hδ_cont.div_const p) ?_)
      intro R hR
      have hδ0 : 0 < deltaOfRate p R := by
        linarith [(deltaOfRate_spec hp0.le hp1.le hR.1 hR.2).1.1]
      exact (div_pos hδ0 hp0).ne'
    · refine (continuousOn_const.sub hδ_cont).mul
        (Real.continuousOn_log.comp ((continuousOn_const.sub hδ_cont).div_const (1 - p)) ?_)
      intro R hR
      have hδ1 : 0 < 1 - deltaOfRate p R := by
        linarith [(deltaOfRate_spec hp0.le hp1.le hR.1 hR.2).1.2]
      exact (div_pos hδ1 h1p).ne'
  have hb2_cont : ContinuousOn (randomCodingExponentBranch2 p) (Icc 0 (bscCapacity p)) := by
    rw [show randomCodingExponentBranch2 p = fun R ↦
        Real.log 2 - 2 * Real.log (Real.sqrt (1 - p) + Real.sqrt p) - R
      from funext (randomCodingExponentBranch2_def p)]
    fun_prop
  have hrcr_pos : 0 < rCr p := rCr_pos hp0 hp1
  have hrcr_cap : rCr p < bscCapacity p := rCr_lt_bscCapacity hp0 hp1
  have hunion : Icc (0 : ℝ) (bscCapacity p) = Icc 0 (rCr p) ∪ Icc (rCr p) (bscCapacity p) :=
    (Icc_union_Icc_eq_Icc hrcr_pos.le hrcr_cap.le).symm
  have hleft : ContinuousOn (randomCodingExponent p) (Icc 0 (rCr p)) := by
    refine hb2_cont.mono (Icc_subset_Icc_right hrcr_cap.le) |>.congr fun R hR ↦ ?_
    rw [randomCodingExponent_def, ite_eq_left_iff.mpr (fun h ↦ absurd hR.2 h)]
  have hright : ContinuousOn (randomCodingExponent p) (Icc (rCr p) (bscCapacity p)) := by
    refine hsp_cont.mono (Icc_subset_Icc_left hrcr_pos.le) |>.congr fun R hR ↦ ?_
    rcases hR.1.eq_or_lt with rfl | hgt
    · rw [randomCodingExponent_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
        randomCodingExponentBranch2_rCr_eq_spherePackingExponent hp0 hp1]
    · rw [randomCodingExponent_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt))]
  rw [hunion]
  exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

/-- The random coding exponent $E_r(p, R)$ is strictly positive for $0 < p < 1/2$ and
$0 \leq R < C(p)$. -/
theorem randomCodingExponent_pos {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R < bscCapacity p) : 0 < randomCodingExponent p R := by
  rw [randomCodingExponent_def]
  split_ifs with hRcr
  · have hpos_rcr : 0 < randomCodingExponentBranch2 p (rCr p) := by
      rw [randomCodingExponentBranch2_rCr_eq_spherePackingExponent hp0 hp1,
        ← neg_neg (spherePackingExponent p (rCr p)),
        ← fOne_deltaOfRate_eq_neg_spherePackingExponent hp0 hp1.le
          (rCr_pos hp0 hp1).le (rCr_lt_bscCapacity hp0 hp1).le,
        deltaOfRate_rCr hp0 hp1, neg_pos]
      exact fOne_lt_zero_of_ne hp0 (by linarith)
        ⟨(bZero_pos hp0 hp1).le, by linarith [bZero_lt_half hp0 hp1]⟩
        (p_lt_bZero hp0 hp1).ne'
    have hle : randomCodingExponentBranch2 p (rCr p) ≤ randomCodingExponentBranch2 p R := by
      rw [randomCodingExponentBranch2_def, randomCodingExponentBranch2_def]
      linarith
    linarith
  · rw [← neg_neg (spherePackingExponent p R),
      ← fOne_deltaOfRate_eq_neg_spherePackingExponent hp0 hp1.le hR0 hRC.le, neg_pos]
    obtain ⟨hδ_mem, hδ_eq⟩ := deltaOfRate_spec hp0.le hp1.le hR0 hRC.le
    have hne : deltaOfRate p R ≠ p := by
      intro heq
      rw [heq, ← bscCapacity_def] at hδ_eq
      linarith
    exact fOne_lt_zero_of_ne hp0 (by linarith)
      ⟨by linarith [hδ_mem.1], by linarith [hδ_mem.2]⟩ hne

/-- The random coding exponent $E_r(p, R)$ is nonnegative for $0 < p < 1/2$ and
$0 \leq R \leq C(p)$. -/
theorem randomCodingExponent_nonneg {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) : 0 ≤ randomCodingExponent p R := by
  rcases hRC.eq_or_lt with rfl | hlt
  · rw [randomCodingExponent_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (rCr_lt_bscCapacity hp0 hp1))),
      ← neg_neg (spherePackingExponent p (bscCapacity p)),
      ← fOne_deltaOfRate_eq_neg_spherePackingExponent hp0 hp1.le
        (bscCapacity_nonneg p) le_rfl,
      deltaOfRate_capacity hp0.le hp1.le, fOne_self_eq_zero hp0 (by linarith), neg_zero]
  · exact (randomCodingExponent_pos hp0 hp1 hR0 hlt).le

/-- For $0 < p < 1/2$ and $0 \leq R \leq C(p)$, $E_r(p, R) = 0$ if and only if $R = C(p)$. -/
theorem randomCodingExponent_eq_zero_iff {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) :
    randomCodingExponent p R = 0 ↔ R = bscCapacity p := by
  refine ⟨fun hzero ↦ ?_, fun hEq ↦ ?_⟩
  · by_contra hne
    exact (randomCodingExponent_pos hp0 hp1 hR0 (lt_of_le_of_ne hRC hne)).ne' hzero
  · rw [hEq, randomCodingExponent_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (rCr_lt_bscCapacity hp0 hp1))),
      ← neg_neg (spherePackingExponent p (bscCapacity p)),
      ← fOne_deltaOfRate_eq_neg_spherePackingExponent hp0 hp1.le
        (bscCapacity_nonneg p) le_rfl,
      deltaOfRate_capacity hp0.le hp1.le, fOne_self_eq_zero hp0 (by linarith), neg_zero]

private noncomputable def fTwoLowBranchAux (p R b : ℝ) : ℝ :=
  R - Real.log 2 + Real.log (1 - p) + 2 * binEntropy b + b * Real.log (p / (1 - p))

private lemma hasDerivAt_fTwoLowBranchAux {p R b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fTwoLowBranchAux p R)
      (2 * (Real.log (1 - b) - Real.log b) + Real.log (p / (1 - p))) b := by
  have h1 : HasDerivAt
      (fun x ↦ R - Real.log 2 + Real.log (1 - p) + 2 * binEntropy x + x * Real.log (p / (1 - p)))
      (2 * (Real.log (1 - b) - Real.log b) + 1 * Real.log (p / (1 - p))) b :=
    (((hasDerivAt_binEntropy hb0.ne' hb1.ne).const_mul 2).const_add
      (R - Real.log 2 + Real.log (1 - p))).add
      ((hasDerivAt_id b).mul_const (Real.log (p / (1 - p))))
  rw [one_mul] at h1
  exact h1

private lemma fTwoLowBranchAux_strictMonoOn {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictMonoOn (fTwoLowBranchAux p R) (Icc 0 (bZero p)) := by
  have h1p : 0 < 1 - p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsq : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h1p
  have hb0_pos : 0 < bZero p := bZero_pos hp0 hp1
  have hb0_lt1 : bZero p < 1 := by linarith [bZero_lt_half hp0 hp1]
  have hlog_b0 :
      2 * (Real.log (1 - bZero p) - Real.log (bZero p)) + Real.log (p / (1 - p)) = 0 := by
    have hd : 0 < Real.sqrt (1 - p) + Real.sqrt p := by linarith
    have h1mb0 : 1 - bZero p = Real.sqrt (1 - p) / (Real.sqrt (1 - p) + Real.sqrt p) := by
      rw [bZero_def]
      field_simp [hd.ne']
      ring
    rw [h1mb0, bZero_def, Real.log_div hsq.ne' hd.ne', Real.log_div hsp.ne' hd.ne',
      Real.log_div hp0.ne' h1p.ne']
    have hlp : Real.log p = 2 * Real.log (Real.sqrt p) := by
      rw [← Real.sq_sqrt hp0.le, Real.log_pow]; norm_num
    have hlq : Real.log (1 - p) = 2 * Real.log (Real.sqrt (1 - p)) := by
      rw [← Real.sq_sqrt h1p.le, Real.log_pow]; norm_num
    rw [hlp, hlq]
    ring
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (bZero p))
  · unfold fTwoLowBranchAux
    fun_prop
  · intro b hb
    rw [interior_Icc, mem_Ioo] at hb
    have hb1 : b < 1 := by linarith [hb.2]
    rw [(hasDerivAt_fTwoLowBranchAux hb.1 hb1).deriv, ← hlog_b0]
    have hlog1 : Real.log (1 - bZero p) < Real.log (1 - b) :=
      Real.log_lt_log (by linarith) (by linarith [hb.2])
    have hlog2 : Real.log b < Real.log (bZero p) := Real.log_lt_log hb.1 hb.2
    linarith

private lemma fTwoLowBranchAux_strictAntiOn {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictAntiOn (fTwoLowBranchAux p R) (Icc (bZero p) 1) := by
  have h1p : 0 < 1 - p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsq : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h1p
  have hb0_pos : 0 < bZero p := bZero_pos hp0 hp1
  have hlog_b0 :
      2 * (Real.log (1 - bZero p) - Real.log (bZero p)) + Real.log (p / (1 - p)) = 0 := by
    have hd : 0 < Real.sqrt (1 - p) + Real.sqrt p := by linarith
    have h1mb0 : 1 - bZero p = Real.sqrt (1 - p) / (Real.sqrt (1 - p) + Real.sqrt p) := by
      rw [bZero_def]
      field_simp [hd.ne']
      ring
    rw [h1mb0, bZero_def, Real.log_div hsq.ne' hd.ne', Real.log_div hsp.ne' hd.ne',
      Real.log_div hp0.ne' h1p.ne']
    have hlp : Real.log p = 2 * Real.log (Real.sqrt p) := by
      rw [← Real.sq_sqrt hp0.le, Real.log_pow]; norm_num
    have hlq : Real.log (1 - p) = 2 * Real.log (Real.sqrt (1 - p)) := by
      rw [← Real.sq_sqrt h1p.le, Real.log_pow]; norm_num
    rw [hlp, hlq]
    ring
  apply strictAntiOn_of_deriv_neg (convex_Icc (bZero p) 1)
  · unfold fTwoLowBranchAux
    fun_prop
  · intro b hb
    rw [interior_Icc, mem_Ioo] at hb
    have hb0 : 0 < b := by linarith [hb.1]
    rw [(hasDerivAt_fTwoLowBranchAux hb0 hb.2).deriv, ← hlog_b0]
    have hlog1 : Real.log (1 - b) < Real.log (1 - bZero p) :=
      Real.log_lt_log (by linarith [hb.2]) (by linarith [hb.1])
    have hlog2 : Real.log (bZero p) < Real.log b := Real.log_lt_log hb0_pos hb.1
    linarith

/-- Variational upper bound: for $0 < p < 1/2$, $0 \leq R \leq C(p)$, and every $b \in [0, 1]$,
$f_2(p, R, b) \leq -E_r(p, R)$. -/
theorem fTwo_le_neg_randomCodingExponent {p R b : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) (hb : b ∈ Icc (0 : ℝ) 1) :
    fTwo p R b ≤ -randomCodingExponent p R := by
  obtain ⟨hδ_mem, hδ_eq⟩ := deltaOfRate_spec hp0.le hp1.le hR0 hRC
  have hsp_eq : -spherePackingExponent p R = fOne p (deltaOfRate p R) :=
    (fOne_deltaOfRate_eq_neg_spherePackingExponent hp0 hp1.le hR0 hRC).symm
  by_cases hδ_le_b : deltaOfRate p R ≤ b
  · have hf2_le_f1 : fTwo p R b ≤ fOne p b := by
      rw [fTwo_def]
      linarith [le_max_left (0 : ℝ) (binEntropy (deltaOfRate p R) - binEntropy b)]
    have hf1_le : fOne p b ≤ fOne p (deltaOfRate p R) :=
      (fOne_strictAntiOn hp0 (by linarith)).antitoneOn
        ⟨hδ_mem.1, by linarith [hδ_mem.2]⟩ ⟨le_trans hδ_mem.1 hδ_le_b, hb.2⟩ hδ_le_b
    rw [randomCodingExponent_def]
    split_ifs with hRcr
    · have hf2_b0 : fTwo p R (bZero p) = -randomCodingExponentBranch2 p R :=
        fTwo_bZero_eq hp0 hp1 hR0 hRcr
      have hbin_ge : binEntropy (bZero p) ≤ binEntropy (deltaOfRate p R) := by
        rw [rCr_def] at hRcr; linarith
      have hb0_le_δ : bZero p ≤ deltaOfRate p R := by
        by_contra hgt
        push Not at hgt
        have hlt := binEntropy_strictMonoOn
          ⟨by linarith [hδ_mem.1], by linarith [hδ_mem.2]⟩
          ⟨(bZero_pos hp0 hp1).le, by linarith [bZero_lt_half hp0 hp1]⟩ hgt
        linarith
      have hf2_δ_le : fTwo p R (deltaOfRate p R) ≤ fTwo p R (bZero p) := by
        have hlow_δ : fTwo p R (deltaOfRate p R) = fTwoLowBranchAux p R (deltaOfRate p R) := by
          rw [fTwo_def, sub_self, max_self, neg_zero, zero_add, fOne_def, fTwoLowBranchAux]
          linarith
        have hlow_b0 : fTwo p R (bZero p) = fTwoLowBranchAux p R (bZero p) := by
          rw [fTwo_def, max_eq_right (sub_nonneg.mpr hbin_ge), fOne_def, fTwoLowBranchAux]
          linarith
        rw [hlow_δ, hlow_b0]
        exact (fTwoLowBranchAux_strictAntiOn hp0 hp1).antitoneOn
          ⟨le_rfl, by linarith [bZero_lt_half hp0 hp1]⟩
          ⟨hb0_le_δ, by linarith [hδ_mem.2]⟩ hb0_le_δ
      have hf1_δ : fTwo p R (deltaOfRate p R) = fOne p (deltaOfRate p R) := by
        rw [fTwo_def, sub_self, max_self, neg_zero, zero_add]
      linarith
    · linarith
  · push Not at hδ_le_b
    have hbin_le : binEntropy b ≤ binEntropy (deltaOfRate p R) :=
      binEntropy_strictMonoOn.monotoneOn
        ⟨hb.1, by linarith [hδ_mem.2]⟩
        ⟨by linarith [hδ_mem.1], by linarith [hδ_mem.2]⟩ hδ_le_b.le
    have hf2_eq_low : fTwo p R b = fTwoLowBranchAux p R b := by
      rw [fTwo_def, max_eq_right (sub_nonneg.mpr hbin_le), fOne_def, fTwoLowBranchAux]
      linarith
    rw [randomCodingExponent_def]
    split_ifs with hRcr
    · rw [← fTwo_bZero_eq hp0 hp1 hR0 hRcr]
      have hbin_ge : binEntropy (bZero p) ≤ binEntropy (deltaOfRate p R) := by
        rw [rCr_def] at hRcr; linarith
      have hf2_b0_low : fTwo p R (bZero p) = fTwoLowBranchAux p R (bZero p) := by
        rw [fTwo_def, max_eq_right (sub_nonneg.mpr hbin_ge), fOne_def, fTwoLowBranchAux]
        linarith
      rw [hf2_eq_low, hf2_b0_low]
      rcases le_total b (bZero p) with hle | hge
      · exact (fTwoLowBranchAux_strictMonoOn hp0 hp1).monotoneOn
          ⟨hb.1, hle⟩ ⟨(bZero_pos hp0 hp1).le, le_rfl⟩ hle
      · exact (fTwoLowBranchAux_strictAntiOn hp0 hp1).antitoneOn
          ⟨le_rfl, by linarith [bZero_lt_half hp0 hp1]⟩
          ⟨hge, hb.2⟩ hge
    · push Not at hRcr
      have hbin_lt : binEntropy (deltaOfRate p R) < binEntropy (bZero p) := by
        rw [rCr_def] at hRcr; linarith
      have hδ_lt_b0 : deltaOfRate p R < bZero p := by
        by_contra hge
        push Not at hge
        have hle := binEntropy_strictMonoOn.monotoneOn
          ⟨(bZero_pos hp0 hp1).le, by linarith [bZero_lt_half hp0 hp1]⟩
          ⟨by linarith [hδ_mem.1], by linarith [hδ_mem.2]⟩ hge
        linarith
      have hf2_δ_low : fTwo p R (deltaOfRate p R) = fTwoLowBranchAux p R (deltaOfRate p R) := by
        rw [fTwo_def, sub_self, max_self, neg_zero, zero_add, fOne_def, fTwoLowBranchAux]
        linarith
      have hf1_δ : fTwo p R (deltaOfRate p R) = fOne p (deltaOfRate p R) := by
        rw [fTwo_def, sub_self, max_self, neg_zero, zero_add]
      have hlow_le : fTwoLowBranchAux p R b ≤ fTwoLowBranchAux p R (deltaOfRate p R) :=
        (fTwoLowBranchAux_strictMonoOn hp0 hp1).monotoneOn
          ⟨hb.1, le_trans hδ_le_b.le hδ_lt_b0.le⟩
          ⟨by linarith [hδ_mem.1], hδ_lt_b0.le⟩ hδ_le_b.le
      linarith

/-- Variational attainment: for $0 < p < 1/2$ and $0 \leq R \leq C(p)$, there exists
$b \in [p, \delta_R]$ attaining $f_2(p, R, b) = -E_r(p, R)$. -/
theorem exists_fTwo_eq_neg_randomCodingExponent {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) :
    ∃ b ∈ Icc p (deltaOfRate p R), fTwo p R b = -randomCodingExponent p R := by
  obtain ⟨hδ_mem, hδ_eq⟩ := deltaOfRate_spec hp0.le hp1.le hR0 hRC
  rw [randomCodingExponent_def]
  split_ifs with hRcr
  · have hbin_ge : binEntropy (bZero p) ≤ binEntropy (deltaOfRate p R) := by
      rw [rCr_def] at hRcr; linarith
    have hb0_le_δ : bZero p ≤ deltaOfRate p R := by
      by_contra hgt
      push Not at hgt
      have hlt := binEntropy_strictMonoOn
        ⟨by linarith [hδ_mem.1], by linarith [hδ_mem.2]⟩
        ⟨(bZero_pos hp0 hp1).le, by linarith [bZero_lt_half hp0 hp1]⟩ hgt
      linarith
    exact ⟨bZero p, ⟨(p_lt_bZero hp0 hp1).le, hb0_le_δ⟩, fTwo_bZero_eq hp0 hp1 hR0 hRcr⟩
  · refine ⟨deltaOfRate p R, ⟨hδ_mem.1, le_rfl⟩, ?_⟩
    rw [fTwo_def, sub_self, max_self, neg_zero, zero_add,
      fOne_deltaOfRate_eq_neg_spherePackingExponent hp0 hp1.le hR0 hRC]

end Papers.arxiv_2605_19991

end
