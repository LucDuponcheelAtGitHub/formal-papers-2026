module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyad Ahmed, Paul Sheridan, Michael
   McIsaac, Aitazaz A. Farooque, "Common TF-IDF variants arise as key components in the test
   statistic of a penalized likelihood-ratio test for word burstiness", arXiv:2604.00672 (v2),
   https://arxiv.org/abs/2604.00672. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2604_00672.PenalizedMLE
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Stirling Approximation of the Precision Penalty and Binomial Null Likelihood

This module formalizes the Stirling approximation of $\log \Gamma(z)$ and of the gamma precision
penalty $\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$ evaluated at $\hat{\alpha}_{0i}$ (Appendix A.2),
the asymptotic growth $\log((k - 1)!) = k \log k - k + O(\log k)$ noted in Section 5.2, and the
binomial null hypothesis log-likelihood $\ell_0(\theta)$ and global optimality of its maximum
likelihood estimator $\hat{\theta}_i = n_i / n$ (Section 5.1) of Ahmed, Sheridan, McIsaac, and
Farooque (`arXiv:2604.00672v2`).

## Main declarations

* `Papers.arxiv_2604_00672.stirlingApproxLogGamma`,
  `abs_log_Gamma_sub_stirlingApproxLogGamma_le`, and `isBigO_log_pred_factorial_sub`: real Stirling
  approximation for $\log \Gamma(z)$ with explicit error bound $2 / z$, and $k \log k - k$ leading
  asymptotic order of $\log((k - 1)!)$.
* `Papers.arxiv_2604_00672.invCV`, `log_gammaPenaltyPDF_at_mle_eq`, `logGammaPenaltyApprox`,
  `abs_log_gammaPenaltyPDF_at_mle_sub_approx_le`, and
  `tendsto_log_gammaPenaltyPDF_at_mle_atTop`: exact and Stirling-approximated log-gamma penalty at
  $\hat{\alpha}_{0i}$, error bound $2 / \eta^2$, and divergence to $+\infty$ as $\sigma \to 0^+$.
* `Papers.arxiv_2604_00672.binomialDocLogLik`, `binomialCollLogLik`,
  `binomialCollLogLik_le_mle`, and `binomialCollLogLik_eq_mle_iff`: binomial null log-likelihood
  and strict global optimality of $\hat{\theta}_i = n_i / n$ on $(0, 1)$.

## Source correspondence

* Section 5.1: binomial null hypothesis $\mathcal{H}_0$ and
  null MLE $\hat{\theta}_i = n_i / n$.
* Section 5.2: $n_{ij} \log n_{ij} - n_{ij}$ growth of
  $\log((n_{ij} - 1)!)$.
* Appendix A.2: evaluation and Stirling approximation of
  $\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00672

open Asymptotics Filter Topology

section StirlingAndGammaPenalty

/-- Leading-order Stirling approximation $(z - \tfrac{1}{2}) \log z - z + \log \sqrt{2\pi}$
for $\log \Gamma(z)$ on $z > 0$. -/
noncomputable def stirlingApproxLogGamma (z : ℝ) : ℝ :=
  (z - 1 / 2) * Real.log z - z + Real.log (Real.sqrt (2 * Real.pi))

/-- Unfolding lemma for `stirlingApproxLogGamma`. -/
theorem stirlingApproxLogGamma_def (z : ℝ) :
    stirlingApproxLogGamma z =
      (z - 1 / 2) * Real.log z - z + Real.log (Real.sqrt (2 * Real.pi)) := by
  rfl

/-- Explicit real Stirling error bound: for every $z > 0$,
$|\log \Gamma(z) - ((z - \tfrac{1}{2}) \log z - z + \log \sqrt{2\pi})| \le 2 / z$. -/
theorem abs_log_Gamma_sub_stirlingApproxLogGamma_le {z : ℝ} (hz : 0 < z) :
    |Real.log (Real.Gamma z) - stirlingApproxLogGamma z| ≤ 2 / z := by
  have harg : |(z : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hz.le, abs_zero]
    linarith [Real.pi_pos]
  have hbound := TauCeti.abs_log_norm_Gamma_sub_stirling_le
    (s := (z : ℂ)) (δ := Real.pi / 2) Real.pi_div_two_pos (half_lt_self Real.pi_pos) harg
    (Complex.ofReal_ne_zero.mpr hz.ne')
  have hgam_pos : 0 < Real.Gamma z := Real.Gamma_pos_of_pos hz
  have hnorm_gam : ‖Complex.Gamma (z : ℂ)‖ = Real.Gamma z := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hgam_pos.le]
  have hnorm_z : ‖(z : ℂ)‖ = z := by
    rw [Complex.norm_real, Real.norm_of_nonneg hz.le]
  have hsqrt : Real.log (Real.sqrt (2 * Real.pi)) = Real.log (2 * Real.pi) / 2 :=
    Real.log_sqrt (by positivity)
  rw [hnorm_gam, hnorm_z, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hbound
  rwa [stirlingApproxLogGamma_def, hsqrt]

/-- Asymptotic growth of the factorial term $\log((k - 1)!)$ as $k \to \infty$:
$\log((k - 1)!) = k \log k - k + O(\log k)$. -/
theorem isBigO_log_pred_factorial_sub :
    (fun k : ℕ ↦ Real.log (((k - 1).factorial : ℝ)) - ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)))
      =O[atTop] (fun k : ℕ ↦ Real.log (k : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := (1 + |Real.log (Real.sqrt (2 * Real.pi))|) / Real.log 2 + 1 / 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_ge2
  have hlog_pos : 0 < Real.log (k : ℝ) := hlog2.trans_le hlog_ge
  have hgam_eq : ((k - 1).factorial : ℝ) = Real.Gamma (k : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hsub : 2 + m - 1 = m + 1 := by omega
    have hcast : ((2 + m : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hsub, hcast, Real.Gamma_nat_eq_factorial]
  have hst := abs_log_Gamma_sub_stirlingApproxLogGamma_le hk_pos
  have h2k_le : 2 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk_ge2
  have hdecomp :
      Real.log (((k - 1).factorial : ℝ)) - ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) =
        (Real.log (Real.Gamma (k : ℝ)) - stirlingApproxLogGamma (k : ℝ)) -
          (1 / 2) * Real.log (k : ℝ) + Real.log (Real.sqrt (2 * Real.pi)) := by
    rw [hgam_eq, stirlingApproxLogGamma_def]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog_pos, hdecomp]
  have htri1 :
      |(Real.log (Real.Gamma (k : ℝ)) - stirlingApproxLogGamma (k : ℝ)) -
          (1 / 2) * Real.log (k : ℝ) + Real.log (Real.sqrt (2 * Real.pi))| ≤
        |Real.log (Real.Gamma (k : ℝ)) - stirlingApproxLogGamma (k : ℝ)| +
          (1 / 2) * Real.log (k : ℝ) + |Real.log (Real.sqrt (2 * Real.pi))| := by
    calc
      |(Real.log (Real.Gamma (k : ℝ)) - stirlingApproxLogGamma (k : ℝ)) -
          (1 / 2) * Real.log (k : ℝ) + Real.log (Real.sqrt (2 * Real.pi))| ≤
          |(Real.log (Real.Gamma (k : ℝ)) - stirlingApproxLogGamma (k : ℝ)) -
            (1 / 2) * Real.log (k : ℝ)| + |Real.log (Real.sqrt (2 * Real.pi))| :=
        abs_add_le _ _
      _ ≤ |Real.log (Real.Gamma (k : ℝ)) - stirlingApproxLogGamma (k : ℝ)| +
            |(1 / 2) * Real.log (k : ℝ)| + |Real.log (Real.sqrt (2 * Real.pi))| := by
        gcongr
        exact abs_sub _ _
      _ = |Real.log (Real.Gamma (k : ℝ)) - stirlingApproxLogGamma (k : ℝ)| +
            (1 / 2) * Real.log (k : ℝ) + |Real.log (Real.sqrt (2 * Real.pi))| := by
        rw [abs_of_pos (mul_pos (by norm_num) hlog_pos)]
  have hconst_le :
      1 + |Real.log (Real.sqrt (2 * Real.pi))| ≤
        ((1 + |Real.log (Real.sqrt (2 * Real.pi))|) / Real.log 2) * Real.log (k : ℝ) := by
    calc
      1 + |Real.log (Real.sqrt (2 * Real.pi))| =
          ((1 + |Real.log (Real.sqrt (2 * Real.pi))|) / Real.log 2) * Real.log 2 :=
        (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ ((1 + |Real.log (Real.sqrt (2 * Real.pi))|) / Real.log 2) * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  have hC_def :
      C * Real.log (k : ℝ) =
        ((1 + |Real.log (Real.sqrt (2 * Real.pi))|) / Real.log 2) * Real.log (k : ℝ) +
          (1 / 2) * Real.log (k : ℝ) := by
    dsimp only [C]
    ring
  linarith

/-- Inverse coefficient of variation $\eta = \mu / \sigma$ of the gamma precision prior. -/
noncomputable def invCV (μ σ : ℝ) : ℝ :=
  μ / σ

/-- Unfolding lemma for `invCV`. -/
theorem invCV_def (μ σ : ℝ) : invCV μ σ = μ / σ := by
  rfl

/-- Representation of $\hat{\alpha}_{0i}$ in terms of $\eta = \mu / \sigma$ and $r_i$:
$\hat{\alpha}_{0i} = \frac{\sigma^2}{\mu} (\eta^2 - r_i)$. -/
theorem penalizedPrecisionMLE_eq_invCV {m d : ℕ} (n : Fin m → Fin d → ℕ) (i : Fin m)
    (μ σ : ℝ) :
    penalizedPrecisionMLE n i μ (σ ^ 2) =
      (σ ^ 2 / μ) * (invCV μ σ ^ 2 - (rIndex n i : ℝ)) := by
  rw [penalizedPrecisionMLE_def, invCV_def, rIndex_cast_eq, div_pow]
  ring

/-- Exact logarithm of the gamma precision penalty evaluated at $\hat{\alpha}_{0i}$ for
$\mu > 0$, $\sigma > 0$, and $\eta^2 > r_i$:
$$\log f(\hat{\alpha}_{0i}; \mu, \sigma^2) =
  (\eta^2 - 1) \log(\eta^2 - r_i) + \log \frac{\mu}{\sigma^2} - (\eta^2 - r_i) -
  \log \Gamma(\eta^2).$$ -/
theorem log_gammaPenaltyPDF_at_mle_eq {m d : ℕ} (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hr : (rIndex n i : ℝ) < invCV μ σ ^ 2) :
    Real.log (gammaPenaltyPDF μ (σ ^ 2) (penalizedPrecisionMLE n i μ (σ ^ 2))) =
      (invCV μ σ ^ 2 - 1) * Real.log (invCV μ σ ^ 2 - (rIndex n i : ℝ)) +
        Real.log (μ / σ ^ 2) - (invCV μ σ ^ 2 - (rIndex n i : ℝ)) -
        Real.log (Real.Gamma (invCV μ σ ^ 2)) := by
  have hσsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hη_sq : μ ^ 2 / σ ^ 2 = invCV μ σ ^ 2 := by rw [invCV_def, div_pow]
  have hα₀ : 0 < penalizedPrecisionMLE n i μ (σ ^ 2) :=
    (penalizedPrecisionMLE_pos_iff n i hμ hσsq).mpr (by rwa [hη_sq])
  have hdiff : 0 < invCV μ σ ^ 2 - (rIndex n i : ℝ) := sub_pos.mpr hr
  rw [log_gammaPenaltyPDF_eq hμ hσsq hα₀, hη_sq, penalizedPrecisionMLE_eq_invCV n i μ σ,
    Real.log_mul (div_pos hσsq hμ).ne' hdiff.ne']
  have hlog_inv : Real.log (σ ^ 2 / μ) = -Real.log (μ / σ ^ 2) := by
    rw [← Real.log_inv, inv_div]
  have hmul_cancel :
      (μ / σ ^ 2) * ((σ ^ 2 / μ) * (invCV μ σ ^ 2 - (rIndex n i : ℝ))) =
        invCV μ σ ^ 2 - (rIndex n i : ℝ) := by
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hσ_ne : σ ^ 2 ≠ 0 := hσsq.ne'
    field_simp
  rw [hlog_inv, hmul_cancel]
  ring

/-- Stirling-approximated logarithm of the gamma precision penalty at $\hat{\alpha}_{0i}$:
$$(\eta^2 - 1) \log(\eta^2 - r_i) - \log \mu + r_i -
  \left(\eta^2 - \tfrac{3}{2}\right) \log \eta^2 - \log \sqrt{2\pi}.$$ -/
noncomputable def logGammaPenaltyApprox {m d : ℕ} (n : Fin m → Fin d → ℕ) (i : Fin m)
    (μ σ : ℝ) : ℝ :=
  (invCV μ σ ^ 2 - 1) * Real.log (invCV μ σ ^ 2 - (rIndex n i : ℝ)) - Real.log μ +
    (rIndex n i : ℝ) - (invCV μ σ ^ 2 - 3 / 2) * Real.log (invCV μ σ ^ 2) -
    Real.log (Real.sqrt (2 * Real.pi))

/-- Unfolding lemma for `logGammaPenaltyApprox`. -/
theorem logGammaPenaltyApprox_def {m d : ℕ} (n : Fin m → Fin d → ℕ) (i : Fin m)
    (μ σ : ℝ) :
    logGammaPenaltyApprox n i μ σ =
      (invCV μ σ ^ 2 - 1) * Real.log (invCV μ σ ^ 2 - (rIndex n i : ℝ)) - Real.log μ +
        (rIndex n i : ℝ) - (invCV μ σ ^ 2 - 3 / 2) * Real.log (invCV μ σ ^ 2) -
        Real.log (Real.sqrt (2 * Real.pi)) := by
  rfl

/-- Exact identity relating $\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$ and
`logGammaPenaltyApprox` via the Stirling remainder at $z = \eta^2$. -/
theorem log_gammaPenaltyPDF_at_mle_sub_approx_eq {m d : ℕ} (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hr : (rIndex n i : ℝ) < invCV μ σ ^ 2) :
    Real.log (gammaPenaltyPDF μ (σ ^ 2) (penalizedPrecisionMLE n i μ (σ ^ 2))) -
        logGammaPenaltyApprox n i μ σ =
      -(Real.log (Real.Gamma (invCV μ σ ^ 2)) - stirlingApproxLogGamma (invCV μ σ ^ 2)) := by
  rw [log_gammaPenaltyPDF_at_mle_eq n i hμ hσ hr, logGammaPenaltyApprox_def,
    stirlingApproxLogGamma_def]
  have hη_pos : 0 < invCV μ σ ^ 2 := pow_pos (div_pos hμ hσ) 2
  have hratio : μ / σ ^ 2 = invCV μ σ ^ 2 / μ := by
    rw [invCV_def]
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    field_simp
  rw [hratio, Real.log_div hη_pos.ne' hμ.ne']
  ring

/-- Explicit error bound for the Stirling approximation of
$\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$: the approximation error is at most $2 / \eta^2$. -/
theorem abs_log_gammaPenaltyPDF_at_mle_sub_approx_le {m d : ℕ} (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hr : (rIndex n i : ℝ) < invCV μ σ ^ 2) :
    |Real.log (gammaPenaltyPDF μ (σ ^ 2) (penalizedPrecisionMLE n i μ (σ ^ 2))) -
        logGammaPenaltyApprox n i μ σ| ≤ 2 / invCV μ σ ^ 2 := by
  rw [log_gammaPenaltyPDF_at_mle_sub_approx_eq n i hμ hσ hr, abs_neg]
  exact abs_log_Gamma_sub_stirlingApproxLogGamma_le (pow_pos (div_pos hμ hσ) 2)

/-- In the small-variance / high-inverse-CV Stirling regime ($\sigma \to 0^+$ with $\mu > 0$
fixed), $\log f(\hat{\alpha}_{0i}; \mu, \sigma^2) \to +\infty$. -/
theorem tendsto_log_gammaPenaltyPDF_at_mle_atTop {m d : ℕ} (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ : ℝ} (hμ : 0 < μ) :
    Tendsto
      (fun σ : ℝ ↦ Real.log (gammaPenaltyPDF μ (σ ^ 2) (penalizedPrecisionMLE n i μ (σ ^ 2))))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  set R : ℝ := (rIndex n i : ℝ)
  have hR_ge1 : 1 ≤ R := Nat.one_le_cast.mpr (rIndex_pos n i)
  have hR_pos : 0 < R := by linarith
  have hη_atTop : Tendsto (fun σ : ℝ ↦ invCV μ σ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h_eq : (fun σ : ℝ ↦ invCV μ σ) = fun σ : ℝ ↦ μ * σ⁻¹ := by
      ext σ; rw [invCV_def, div_eq_mul_inv]
    rw [h_eq]
    exact Filter.Tendsto.const_mul_atTop hμ tendsto_inv_nhdsGT_zero
  have hηsq_atTop : Tendsto (fun σ : ℝ ↦ invCV μ σ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hη_atTop
  have h_lower : ∀ᶠ σ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1 / 2) * Real.log (invCV μ σ ^ 2) +
          (-(R + Real.log μ + Real.log (Real.sqrt (2 * Real.pi)) + 1)) ≤
        Real.log (gammaPenaltyPDF μ (σ ^ 2) (penalizedPrecisionMLE n i μ (σ ^ 2))) := by
    have h_pos : ∀ᶠ σ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < σ := self_mem_nhdsWithin
    have h_large : ∀ᶠ σ : ℝ in nhdsWithin 0 (Set.Ioi 0), 2 * R < invCV μ σ ^ 2 :=
      hηsq_atTop.eventually_gt_atTop (2 * R)
    filter_upwards [h_pos, h_large] with σ hσ hη2R
    set z : ℝ := invCV μ σ ^ 2
    have hz_gt_R : R < z := by linarith
    have hz_gt_2 : 2 < z := by linarith
    have hdiff_gt : z / 2 < z - R := by linarith
    have hdiff_pos : 0 < z - R := by linarith
    have hz_pos : 0 < z := by linarith
    have hst_err := abs_log_gammaPenaltyPDF_at_mle_sub_approx_le n i hμ hσ hz_gt_R
    have herr_le1 : 2 / z ≤ 1 := (div_le_one hz_pos).mpr hz_gt_2.le
    have h_approx_le :
        logGammaPenaltyApprox n i μ σ - 1 ≤
          Real.log (gammaPenaltyPDF μ (σ ^ 2) (penalizedPrecisionMLE n i μ (σ ^ 2))) := by
      have h1 := neg_le_of_abs_le hst_err
      linarith
    have hlog_bound : Real.log z - Real.log (z - R) ≤ 2 * R / z := by
      calc
        Real.log z - Real.log (z - R) = Real.log (z / (z - R)) :=
          (Real.log_div hz_pos.ne' hdiff_pos.ne').symm
        _ ≤ z / (z - R) - 1 := Real.log_le_sub_one_of_pos (div_pos hz_pos hdiff_pos)
        _ = R / (z - R) := by field_simp; ring
        _ ≤ R / (z / 2) := div_le_div_of_nonneg_left hR_pos.le (half_pos hz_pos) hdiff_gt.le
        _ = 2 * R / z := by ring
    have hmul_bound : (z - 1) * (Real.log z - Real.log (z - R)) ≤ 2 * R := by
      calc
        (z - 1) * (Real.log z - Real.log (z - R)) ≤ (z - 1) * (2 * R / z) :=
          mul_le_mul_of_nonneg_left hlog_bound (by linarith)
        _ ≤ z * (2 * R / z) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by positivity) hz_pos.le)
        _ = 2 * R := mul_div_cancel₀ _ hz_pos.ne'
    have h_alg :
        (z - 1) * Real.log (z - R) - (z - 3 / 2) * Real.log z =
          (1 / 2) * Real.log z - (z - 1) * (Real.log z - Real.log (z - R)) := by
      ring
    rw [logGammaPenaltyApprox_def] at h_approx_le
    dsimp only [z, R] at h_alg hmul_bound ⊢
    linarith
  have hlog_atTop :
      Tendsto (fun σ : ℝ ↦ (1 / 2) * Real.log (invCV μ σ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (Real.tendsto_log_atTop.comp hηsq_atTop)
  exact tendsto_atTop_mono' _ h_lower
    (tendsto_atTop_add_const_right _ _ hlog_atTop)

end StirlingAndGammaPenalty

section BinomialNullLikelihood

variable {m d : ℕ}

/-- Binomial document log-likelihood $\ell_0(\theta \mid d_j) =
\log \binom{n_j}{n_{ij}} + n_{ij} \log \theta + n_{\neg ij} \log(1 - \theta)$. -/
noncomputable def binomialDocLogLik (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d)
    (θ : ℝ) : ℝ :=
  Real.log ((docLen n j).choose (n i j) : ℝ) + (n i j : ℝ) * Real.log θ +
    (compCount n i j : ℝ) * Real.log (1 - θ)

/-- Unfolding lemma for `binomialDocLogLik`. -/
theorem binomialDocLogLik_def (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) (θ : ℝ) :
    binomialDocLogLik n i j θ =
      Real.log ((docLen n j).choose (n i j) : ℝ) + (n i j : ℝ) * Real.log θ +
        (compCount n i j : ℝ) * Real.log (1 - θ) := by
  rfl

/-- Exponentiating `binomialDocLogLik` recovers `binomialPMF` for $\theta \in (0, 1)$. -/
theorem exp_binomialDocLogLik_eq_binomialPMF (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Real.exp (binomialDocLogLik n i j θ) = binomialPMF (docLen n j) (n i j) θ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hch : (0 : ℝ) < ((docLen n j).choose (n i j) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (tf_le_docLen n i j))
  rw [binomialDocLogLik_def, binomialPMF_def, ← compCount_def,
    Real.exp_add, Real.exp_add, Real.exp_log hch,
    Real.exp_nat_mul, Real.exp_log hθ0, Real.exp_nat_mul, Real.exp_log h1θ]

/-- Binomial collection log-likelihood $\ell_0(\theta) = \sum_{j=1}^d \ell_0(\theta \mid d_j)$
under the non-bursty null hypothesis $\mathcal{H}_0$. -/
noncomputable def binomialCollLogLik (n : Fin m → Fin d → ℕ) (i : Fin m) (θ : ℝ) : ℝ :=
  ∑ j : Fin d, binomialDocLogLik n i j θ

/-- Unfolding lemma for `binomialCollLogLik`. -/
theorem binomialCollLogLik_def (n : Fin m → Fin d → ℕ) (i : Fin m) (θ : ℝ) :
    binomialCollLogLik n i θ = ∑ j : Fin d, binomialDocLogLik n i j θ := by
  rfl

/-- Collected form of `binomialCollLogLik`:
$\ell_0(\theta) = \sum_{j=1}^d \log \binom{n_j}{n_{ij}} + n_i \log \theta +
n_{\neg i} \log(1 - \theta)$. -/
theorem binomialCollLogLik_eq_collected (n : Fin m → Fin d → ℕ) (i : Fin m) (θ : ℝ) :
    binomialCollLogLik n i θ =
      (∑ j : Fin d, Real.log ((docLen n j).choose (n i j) : ℝ)) +
        (collFreq n i : ℝ) * Real.log θ + (compCollFreq n i : ℝ) * Real.log (1 - θ) := by
  simp only [binomialCollLogLik_def, binomialDocLogLik_def, collFreq_def, compCollFreq_def,
    Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_mul]

private lemma binomial_kl_bound {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let θ₀ := a / (a + b)
    a * Real.log θ + b * Real.log (1 - θ) ≤ a * Real.log θ₀ + b * Real.log (1 - θ₀) ∧
      (a * Real.log θ + b * Real.log (1 - θ) =
        a * Real.log θ₀ + b * Real.log (1 - θ₀) → θ = θ₀) := by
  intro θ₀
  have hab : 0 < a + b := add_pos ha hb
  have hθ₀_pos : 0 < θ₀ := div_pos ha hab
  have h1θ₀_eq : 1 - θ₀ = b / (a + b) := by dsimp only [θ₀]; field_simp; ring
  have h1θ₀_pos : 0 < 1 - θ₀ := by rw [h1θ₀_eq]; exact div_pos hb hab
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1 : Real.log (θ / θ₀) ≤ θ / θ₀ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hθ0 hθ₀_pos)
  have h2 : Real.log ((1 - θ) / (1 - θ₀)) ≤ (1 - θ) / (1 - θ₀) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1θ h1θ₀_pos)
  have hlog1 : Real.log θ - Real.log θ₀ = Real.log (θ / θ₀) :=
    (Real.log_div hθ0.ne' hθ₀_pos.ne').symm
  have hlog2 : Real.log (1 - θ) - Real.log (1 - θ₀) = Real.log ((1 - θ) / (1 - θ₀)) :=
    (Real.log_div h1θ.ne' h1θ₀_pos.ne').symm
  have hm1 := mul_le_mul_of_nonneg_left h1 ha.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hb.le
  have h_comb : a * (θ / θ₀ - 1) + b * ((1 - θ) / (1 - θ₀) - 1) = 0 := by
    rw [h1θ₀_eq]; dsimp only [θ₀]; field_simp; ring
  have hsub1 := mul_sub a (Real.log θ) (Real.log θ₀)
  have hsub2 := mul_sub b (Real.log (1 - θ)) (Real.log (1 - θ₀))
  rw [hlog1] at hsub1
  rw [hlog2] at hsub2
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hm1_eq : a * Real.log (θ / θ₀) = a * (θ / θ₀ - 1) := by linarith
  have hlog_eq : Real.log (θ / θ₀) = θ / θ₀ - 1 := mul_left_cancel₀ ha.ne' hm1_eq
  have h_one : θ / θ₀ = 1 := by
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hθ0 hθ₀_pos) hne
    linarith
  exact (div_eq_one_iff_eq hθ₀_pos.ne').mp h_one

/-- The collection proportion $\hat{\theta}_i = n_i / n$ globally maximizes the binomial null
log-likelihood $\ell_0(\theta)$ over $\theta \in (0, 1)$. -/
theorem binomialCollLogLik_le_mle (n : Fin m → Fin d → ℕ) (i : Fin m)
    (hni : 0 < collFreq n i) (hnc : 0 < compCollFreq n i)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    binomialCollLogLik n i θ ≤ binomialCollLogLik n i (collProp n i) := by
  have hni' : (0 : ℝ) < (collFreq n i : ℝ) := Nat.cast_pos.mpr hni
  have hnc' : (0 : ℝ) < (compCollFreq n i : ℝ) := Nat.cast_pos.mpr hnc
  have htot_eq : (totalFreq n : ℝ) = (collFreq n i : ℝ) + (compCollFreq n i : ℝ) := by
    exact_mod_cast (collFreq_add_compCollFreq n i).symm
  have hprop :
      collProp n i = (collFreq n i : ℝ) / ((collFreq n i : ℝ) + (compCollFreq n i : ℝ)) := by
    rw [collProp_def, htot_eq]
  rw [binomialCollLogLik_eq_collected, binomialCollLogLik_eq_collected, hprop]
  have hkl := (binomial_kl_bound hni' hnc' hθ0 hθ1).1
  linarith

/-- Strict uniqueness of the binomial null maximum likelihood estimator $\hat{\theta}_i = n_i / n$
on $(0, 1)$. -/
theorem binomialCollLogLik_eq_mle_iff (n : Fin m → Fin d → ℕ) (i : Fin m)
    (hni : 0 < collFreq n i) (hnc : 0 < compCollFreq n i)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    binomialCollLogLik n i θ = binomialCollLogLik n i (collProp n i) ↔ θ = collProp n i := by
  constructor
  · intro heq
    have hni' : (0 : ℝ) < (collFreq n i : ℝ) := Nat.cast_pos.mpr hni
    have hnc' : (0 : ℝ) < (compCollFreq n i : ℝ) := Nat.cast_pos.mpr hnc
    have htot_eq : (totalFreq n : ℝ) = (collFreq n i : ℝ) + (compCollFreq n i : ℝ) := by
      exact_mod_cast (collFreq_add_compCollFreq n i).symm
    have hprop :
        collProp n i = (collFreq n i : ℝ) / ((collFreq n i : ℝ) + (compCollFreq n i : ℝ)) := by
      rw [collProp_def, htot_eq]
    rw [binomialCollLogLik_eq_collected, binomialCollLogLik_eq_collected, hprop] at heq
    rw [hprop]
    exact (binomial_kl_bound hni' hnc' hθ0 hθ1).2 (by linarith)
  · rintro rfl
    rfl

end BinomialNullLikelihood

end Papers.arxiv_2604_00672
