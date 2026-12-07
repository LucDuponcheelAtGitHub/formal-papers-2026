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

public import Papers.arxiv_2604_00672.StirlingPenalty
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Penalized Likelihood-Ratio Test Statistic and TF–IDF Decomposition

This module formalizes the penalized likelihood-ratio (PLR) test statistic
$\lambda_i = -2(\ell_0(\hat{\theta}) - \ell_1(\hat{\boldsymbol{\alpha}}))$ and its exact and
Stirling-approximated decompositions into TF–ICF and BTF–IDF components (Sections 5.1–5.2,
Claim 3) of Ahmed, Sheridan, McIsaac, and Farooque (`arXiv:2604.00672v2`).

## Main declarations

* `Papers.arxiv_2604_00672.plrStat`, `plrStat_eq_exact`, `plrStat_eq_pre_mu`,
  `plrStatExpansion`, `abs_plrStat_sub_plrStatExpansion_le`, and
  `tendsto_plrStat_sub_plrStatExpansion_zero`: exact PLR test statistic
  $\lambda_i = -2(\ell_0(\hat{\theta}) - \ell_1(\hat{\boldsymbol{\alpha}}))$, its pre-Stirling
  identities, and its sharp repaired TF–ICF / BTF–IDF expansion (with error bounded by
  $4 / \eta^2$ and vanishing as $\sigma \to 0^+$).
* `Papers.arxiv_2604_00672.paperUnscaledPlrStat`, `paperPlrExpansion`,
  `abs_paperUnscaledPlrStat_sub_paperPlrExpansion_le`, and
  `tendsto_plrStat_sub_paperPlrExpansion_atTop`: single-penalty variant printed in
  Eqs. `\label{eq:lambda-exact}`–`\label{eq:lambda-tfidf}`, its error bound $2 / \eta^2$, and
  divergence of `plrStat - paperPlrExpansion` to $+\infty$ as $\sigma \to 0^+$.
* `Papers.arxiv_2604_00672.log_factorial_div_pow_btf_eq_of_pos`,
  `invCV_sq_sub_rIndex_neg_of_lt`, and `invCV_sq_sub_rIndex_pos_of_sigma_eq_one`: reduction of
  $\log(n_{ij}! / n_{ij}^{b_{ij}})$ to $\log((n_{ij} - 1)!)$ when $n_{ij} \ge 1$ and parameter
  regimes for $\eta^2 - r_i > 0$.

## Source correspondence

* Section 5.1: null vs. penalized alternative PLR test
  statistic $\lambda_i = -2(\ell_0(\hat{\theta}) - \ell_1(\hat{\boldsymbol{\alpha}}))$.
* Section 5.2 (`\label{subsec:evaluation-of-lrt}`, Claim 3 `\label{cl:cl3}`,
  Eqs. `\label{eq:lambda-exact}`): TF–ICF and
  BTF–IDF decomposition, factorial TF-like term, and $\eta^2 - r_i > 0$ parameter conditions.

## Formalization Notes

In Section 5.2 (`arXiv:2604.00672v2`, derivation of Claim 3), substituting
$\ell_1(\hat{\boldsymbol{\alpha}}) = \sum_{j=1}^d \ell(\hat{\boldsymbol{\alpha}} \mid d_j) +
\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$ into $\lambda_i = -2(\ell_0(\hat{\theta}) -
\ell_1(\hat{\boldsymbol{\alpha}}))$ omits the outer factor of $2$ on
$\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$ (writing $+\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$
rather than $+2\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$), and Claim 3 uses the Section 5
standing choice $\mu = n / d$ implicitly. Both the exact statistic `plrStat` (with repaired
expansion `plrStatExpansion` converging to `plrStat` as $\sigma \to 0^+$) and the printed
single-penalty expression `paperUnscaledPlrStat` (with `paperPlrExpansion`, from which `plrStat`
diverges to $+\infty$ as $\sigma \to 0^+$) are proved below.
-/

public section

namespace Papers.arxiv_2604_00672

open Filter Topology

section PLRStatisticAndDecomposition

variable {m d : ℕ}

/-- Exact penalized likelihood-ratio (PLR) test statistic
$\lambda_i = -2(\ell_0(\hat{\theta}_i) - \ell_1(\hat{\alpha}_i, \hat{\alpha}_{\neg i}))$. -/
noncomputable def plrStat (n : Fin m → Fin d → ℕ) (i : Fin m) (μ σsq : ℝ) : ℝ :=
  -2 * (binomialCollLogLik n i (collProp n i) -
    approxCollLogLik n i (penalizedTargetMLE n i μ σsq)
      (penalizedCompMLE n i μ σsq) μ σsq)

/-- Unfolding lemma for `plrStat`. -/
theorem plrStat_def (n : Fin m → Fin d → ℕ) (i : Fin m) (μ σsq : ℝ) :
    plrStat n i μ σsq =
      -2 * (binomialCollLogLik n i (collProp n i) -
        approxCollLogLik n i (penalizedTargetMLE n i μ σsq)
          (penalizedCompMLE n i μ σsq) μ σsq) := by
  rfl

/-- Unscaled-penalty variant of the PLR test statistic omitting the outer factor of `2` on
$\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$:
$$-2 \sum_{j=1}^d \big(\ell_0(\hat{\theta}_i \mid d_j) -
  \ell(\hat{\boldsymbol{\alpha}} \mid d_j)\big) + \log f(\hat{\alpha}_{0i}; \mu, \sigma^2).$$ -/
noncomputable def paperUnscaledPlrStat (n : Fin m → Fin d → ℕ) (i : Fin m) (μ σsq : ℝ) : ℝ :=
  -2 * (binomialCollLogLik n i (collProp n i) -
      unpenalizedCollLogLik n i (penalizedTargetMLE n i μ σsq)
        (penalizedCompMLE n i μ σsq)) +
    Real.log (gammaPenaltyPDF μ σsq (penalizedPrecisionMLE n i μ σsq))

/-- Unfolding lemma for `paperUnscaledPlrStat`. -/
theorem paperUnscaledPlrStat_def (n : Fin m → Fin d → ℕ) (i : Fin m) (μ σsq : ℝ) :
    paperUnscaledPlrStat n i μ σsq =
      -2 * (binomialCollLogLik n i (collProp n i) -
          unpenalizedCollLogLik n i (penalizedTargetMLE n i μ σsq)
            (penalizedCompMLE n i μ σsq)) +
        Real.log (gammaPenaltyPDF μ σsq (penalizedPrecisionMLE n i μ σsq)) := by
  rfl

/-- Exact discrepancy between `plrStat` and `paperUnscaledPlrStat`: `plrStat` exceeds
`paperUnscaledPlrStat` by exactly one copy of $\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$. -/
theorem plrStat_eq_paperUnscaledPlrStat_add_log_penalty (n : Fin m → Fin d → ℕ) (i : Fin m)
    (μ σsq : ℝ) (hsum : (docFreq n i : ℝ) + (compCollFreq n i : ℝ) ≠ 0) :
    plrStat n i μ σsq =
      paperUnscaledPlrStat n i μ σsq +
        Real.log (gammaPenaltyPDF μ σsq (penalizedPrecisionMLE n i μ σsq)) := by
  rw [plrStat_def, paperUnscaledPlrStat_def, approxCollLogLik_def,
    penalizedTargetMLE_add_penalizedCompMLE n i μ σsq hsum]
  ring

/-- Document-level log-likelihood difference term at the MLEs:
$$n_{ij} \log \frac{n_i \hat{\alpha}_{0i}}{b_i + n_{\neg i}} +
  n_j \log \frac{b_i + n_{\neg i}}{n} +
  b_{ij} \log \frac{n_{ij} (b_i + n_{\neg i})}{b_i \hat{\alpha}_{0i}} - \log(n_{ij}!).$$ -/
noncomputable def docLogLikDiffAtMLE (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d)
    (μ σsq : ℝ) : ℝ :=
  let α₀_hat := penalizedPrecisionMLE n i μ σsq
  let s_i := (docFreq n i : ℝ) + (compCollFreq n i : ℝ)
  (n i j : ℝ) * Real.log (((collFreq n i : ℝ) * α₀_hat) / s_i) +
    (docLen n j : ℝ) * Real.log (s_i / (totalFreq n : ℝ)) +
    (btf n i j : ℝ) * Real.log (((n i j : ℝ) * s_i) / ((docFreq n i : ℝ) * α₀_hat)) -
    Real.log ((n i j).factorial : ℝ)

/-- Unfolding lemma for `docLogLikDiffAtMLE`. -/
theorem docLogLikDiffAtMLE_def (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d)
    (μ σsq : ℝ) :
    docLogLikDiffAtMLE n i j μ σsq =
      (n i j : ℝ) *
          Real.log (((collFreq n i : ℝ) * penalizedPrecisionMLE n i μ σsq) /
            ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) +
        (docLen n j : ℝ) *
          Real.log (((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / (totalFreq n : ℝ)) +
        (btf n i j : ℝ) *
          Real.log (((n i j : ℝ) * ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) /
            ((docFreq n i : ℝ) * penalizedPrecisionMLE n i μ σsq)) -
        Real.log ((n i j).factorial : ℝ) := by
  rfl

/-- Document-by-document identity equating
$\ell_0(\hat{\theta}_i \mid d_j) - \ell(\hat{\boldsymbol{\alpha}} \mid d_j)$ with
`docLogLikDiffAtMLE`. -/
theorem binomialDocLogLik_sub_approxDocLogLik_at_mle (n : Fin m → Fin d → ℕ) (i : Fin m)
    (j : Fin d) {μ σsq : ℝ}
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hα₀ : 0 < penalizedPrecisionMLE n i μ σsq) :
    binomialDocLogLik n i j (collProp n i) -
        approxDocLogLik n i j (penalizedTargetMLE n i μ σsq)
          (penalizedCompMLE n i μ σsq) =
      docLogLikDiffAtMLE n i j μ σsq := by
  have hni : 0 < collFreq n i := (docFreq_pos_iff_collFreq_pos n i).mp hb
  have hb' : (0 : ℝ) < (docFreq n i : ℝ) := Nat.cast_pos.mpr hb
  have hni' : (0 : ℝ) < (collFreq n i : ℝ) := Nat.cast_pos.mpr hni
  have hnc' : (0 : ℝ) < (compCollFreq n i : ℝ) := Nat.cast_pos.mpr hnc
  set s_i : ℝ := (docFreq n i : ℝ) + (compCollFreq n i : ℝ)
  have hs_pos : 0 < s_i := add_pos hb' hnc'
  have htot_eq : (totalFreq n : ℝ) = (collFreq n i : ℝ) + (compCollFreq n i : ℝ) := by
    exact_mod_cast (collFreq_add_compCollFreq n i).symm
  have htot_pos : 0 < (totalFreq n : ℝ) := by linarith
  set α₀_hat := penalizedPrecisionMLE n i μ σsq
  have hsum_hat : penalizedTargetMLE n i μ σsq + penalizedCompMLE n i μ σsq = α₀_hat :=
    penalizedTargetMLE_add_penalizedCompMLE n i μ σsq hs_pos.ne'
  have hle_j : n i j ≤ docLen n j := tf_le_docLen n i j
  have hchoose_log :
      Real.log ((docLen n j).choose (n i j) : ℝ) =
        Real.log ((docLen n j).factorial : ℝ) - Real.log ((n i j).factorial : ℝ) -
          Real.log ((compCount n i j).factorial : ℝ) := by
    rw [Nat.cast_choose (K := ℝ) hle_j, ← compCount_def]
    have hfn : (0 : ℝ) < ((docLen n j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfk : (0 : ℝ) < ((n i j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfc : (0 : ℝ) < ((compCount n i j).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [Real.log_div hfn.ne' (mul_pos hfk hfc).ne', Real.log_mul hfk.ne' hfc.ne']
    ring
  have hcomp_cast : (compCount n i j : ℝ) = (docLen n j : ℝ) - (n i j : ℝ) := by
    rw [compCount_def, Nat.cast_sub hle_j]
  have h1_collProp : 1 - collProp n i = (compCollFreq n i : ℝ) / (totalFreq n : ℝ) := by
    rw [collProp_def, htot_eq]
    field_simp
    ring
  have hlog_p : Real.log (collProp n i) =
      Real.log (collFreq n i : ℝ) - Real.log (totalFreq n : ℝ) := by
    rw [collProp_def, Real.log_div hni'.ne' htot_pos.ne']
  have hlog_1p : Real.log (1 - collProp n i) =
      Real.log (compCollFreq n i : ℝ) - Real.log (totalFreq n : ℝ) := by
    rw [h1_collProp, Real.log_div hnc'.ne' htot_pos.ne']
  have hlog_neg_hat : Real.log (penalizedCompMLE n i μ σsq) =
      Real.log α₀_hat + Real.log (compCollFreq n i : ℝ) - Real.log s_i := by
    rw [penalizedCompMLE_def, Real.log_mul hα₀.ne' (div_pos hnc' hs_pos).ne',
      Real.log_div hnc'.ne' hs_pos.ne']
    ring
  have hlog_term1 :
      Real.log (((collFreq n i : ℝ) * α₀_hat) / s_i) =
        Real.log (collFreq n i : ℝ) + Real.log α₀_hat - Real.log s_i := by
    rw [Real.log_div (mul_pos hni' hα₀).ne' hs_pos.ne', Real.log_mul hni'.ne' hα₀.ne']
  have hlog_term2 :
      Real.log (s_i / (totalFreq n : ℝ)) = Real.log s_i - Real.log (totalFreq n : ℝ) :=
    Real.log_div hs_pos.ne' htot_pos.ne'
  have hbtf_term :
      (btf n i j : ℝ) * Real.log (n i j : ℝ) -
          (btf n i j : ℝ) * Real.log (penalizedTargetMLE n i μ σsq) =
        (btf n i j : ℝ) * Real.log (((n i j : ℝ) * s_i) / ((docFreq n i : ℝ) * α₀_hat)) := by
    rcases Nat.eq_zero_or_pos (n i j) with h0 | hpos
    · have hb0 : btf n i j = 0 := (btf_eq_zero_iff n i j).mpr h0
      simp [hb0]
    · have hb1 : btf n i j = 1 := (btf_eq_one_iff n i j).mpr hpos
      have hk_pos : (0 : ℝ) < (n i j : ℝ) := Nat.cast_pos.mpr hpos
      rw [hb1, Nat.cast_one, one_mul, one_mul, one_mul, penalizedTargetMLE_def,
        Real.log_mul hα₀.ne' (div_pos hb' hs_pos).ne', Real.log_div hb'.ne' hs_pos.ne',
        Real.log_div (mul_pos hk_pos hs_pos).ne' (mul_pos hb' hα₀).ne',
        Real.log_mul hk_pos.ne' hs_pos.ne', Real.log_mul hb'.ne' hα₀.ne']
      ring
  rw [binomialDocLogLik_def, approxDocLogLik_def, docLogLikDiffAtMLE_def,
    hsum_hat, hchoose_log, hcomp_cast, hlog_p, hlog_1p, hlog_neg_hat, hlog_term1, hlog_term2]
  linear_combination hbtf_term

/-- Exact pre-Stirling evaluation of `plrStat` at the null and penalized alternative MLEs:
$$\lambda_i = -2 \sum_{j=1}^d \mathrm{docLogLikDiffAtMLE}_{ij} +
  2 \log f(\hat{\alpha}_{0i}; \mu, \sigma^2).$$ -/
theorem plrStat_eq_exact (n : Fin m → Fin d → ℕ) (i : Fin m) {μ σsq : ℝ}
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hα₀ : 0 < penalizedPrecisionMLE n i μ σsq) :
    plrStat n i μ σsq =
      -2 * (∑ j : Fin d, docLogLikDiffAtMLE n i j μ σsq) +
        2 * Real.log (gammaPenaltyPDF μ σsq (penalizedPrecisionMLE n i μ σsq)) := by
  have hs_ne : (docFreq n i : ℝ) + (compCollFreq n i : ℝ) ≠ 0 :=
    (add_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hnc)).ne'
  rw [plrStat_def, approxCollLogLik_def, binomialCollLogLik_def, unpenalizedCollLogLik_def,
    penalizedTargetMLE_add_penalizedCompMLE n i μ σsq hs_ne]
  have hsum :
      ∑ j : Fin d, binomialDocLogLik n i j (collProp n i) -
          ∑ j : Fin d, approxDocLogLik n i j (penalizedTargetMLE n i μ σsq)
            (penalizedCompMLE n i μ σsq) =
        ∑ j : Fin d, docLogLikDiffAtMLE n i j μ σsq := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦
      binomialDocLogLik_sub_approxDocLogLik_at_mle n i j hb hnc hα₀
  linarith

/-- Exact pre-Stirling evaluation of `paperUnscaledPlrStat`:
$$-2 \sum_{j=1}^d \mathrm{docLogLikDiffAtMLE}_{ij} +
  \log f(\hat{\alpha}_{0i}; \mu, \sigma^2).$$ -/
theorem paperUnscaledPlrStat_eq_exact (n : Fin m → Fin d → ℕ) (i : Fin m) {μ σsq : ℝ}
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hα₀ : 0 < penalizedPrecisionMLE n i μ σsq) :
    paperUnscaledPlrStat n i μ σsq =
      -2 * (∑ j : Fin d, docLogLikDiffAtMLE n i j μ σsq) +
        Real.log (gammaPenaltyPDF μ σsq (penalizedPrecisionMLE n i μ σsq)) := by
  have hs_ne : (docFreq n i : ℝ) + (compCollFreq n i : ℝ) ≠ 0 :=
    (add_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hnc)).ne'
  have h1 := plrStat_eq_paperUnscaledPlrStat_add_log_penalty n i μ σsq hs_ne
  have h2 := plrStat_eq_exact n i hb hnc hα₀
  linarith

/-- Pre-$\mu$ substitution formula for `plrStat` expanding $\hat{\alpha}_{0i}$ in terms of general
$(\mu, \sigma^2)$ prior to setting $\mu = n / d$. -/
theorem plrStat_eq_pre_mu (n : Fin m → Fin d → ℕ) (i : Fin m) {μ σsq : ℝ}
    (hμ : μ ≠ 0) (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hα₀ : 0 < penalizedPrecisionMLE n i μ σsq) :
    let s_i := (docFreq n i : ℝ) + (compCollFreq n i : ℝ)
    let c_i := (docFreq n i : ℝ) - (collFreq n i : ℝ) - 1 + μ ^ 2 / σsq
    plrStat n i μ σsq =
      -2 * (∑ j : Fin d,
          ((n i j : ℝ) * Real.log (((collFreq n i : ℝ) * σsq * c_i) / (μ * s_i)) +
            (docLen n j : ℝ) * Real.log (s_i / (totalFreq n : ℝ)) +
            (btf n i j : ℝ) * Real.log ((μ * (n i j : ℝ) * s_i) /
              ((docFreq n i : ℝ) * σsq * c_i)) -
            Real.log ((n i j).factorial : ℝ))) +
        2 * Real.log (gammaPenaltyPDF μ σsq (penalizedPrecisionMLE n i μ σsq)) := by
  intro s_i c_i
  rw [plrStat_eq_exact n i hb hnc hα₀]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [docLogLikDiffAtMLE_def, penalizedPrecisionMLE_def]
  have hs_ne : s_i ≠ 0 := (add_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hnc)).ne'
  have hb_ne : (docFreq n i : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  have h1 :
      ((collFreq n i : ℝ) * (σsq / μ * c_i)) / s_i =
        ((collFreq n i : ℝ) * σsq * c_i) / (μ * s_i) := by
    field_simp
  have h2 :
      ((n i j : ℝ) * s_i) / ((docFreq n i : ℝ) * (σsq / μ * c_i)) =
        (μ * (n i j : ℝ) * s_i) / ((docFreq n i : ℝ) * σsq * c_i) := by
    field_simp
  dsimp only [s_i, c_i] at h1 h2 ⊢
  rw [h1, h2]

/-- Summed TF–ICF and BTF–IDF identity for the document log-likelihood differences when
$\mu = n / d$ (`meanDocLen n`) and $\eta^2 > r_i$. -/
theorem neg_two_mul_sum_docLogLikDiffAtMLE_eq (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σ : ℝ} (hd : 0 < d) (hμ_mean : μ = meanDocLen n) (hσ : 0 < σ)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hr : (rIndex n i : ℝ) < invCV μ σ ^ 2) :
    -2 * (∑ j : Fin d, docLogLikDiffAtMLE n i j μ (σ ^ 2)) =
      2 * (∑ j : Fin d,
          (tficf n i j - btfidf n i j +
            Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j))) +
        2 * (totalFreq n : ℝ) *
          Real.log ((totalFreq n : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) +
        2 * ((collFreq n i : ℝ) - (docFreq n i : ℝ)) *
          Real.log (((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / ((d : ℝ) * σ ^ 2)) -
        2 * (docFreq n i : ℝ) * Real.log μ -
        2 * ((collFreq n i : ℝ) - (docFreq n i : ℝ)) *
          Real.log (invCV μ σ ^ 2 - (rIndex n i : ℝ)) := by
  have hni : 0 < collFreq n i := (docFreq_pos_iff_collFreq_pos n i).mp hb
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hb' : (0 : ℝ) < (docFreq n i : ℝ) := Nat.cast_pos.mpr hb
  have hni' : (0 : ℝ) < (collFreq n i : ℝ) := Nat.cast_pos.mpr hni
  have hnc' : (0 : ℝ) < (compCollFreq n i : ℝ) := Nat.cast_pos.mpr hnc
  set s_i : ℝ := (docFreq n i : ℝ) + (compCollFreq n i : ℝ)
  have hs_pos : 0 < s_i := add_pos hb' hnc'
  have htot_eq : (totalFreq n : ℝ) = (collFreq n i : ℝ) + (compCollFreq n i : ℝ) := by
    exact_mod_cast (collFreq_add_compCollFreq n i).symm
  have htot_pos : 0 < (totalFreq n : ℝ) := by linarith
  have hμ : 0 < μ := by rw [hμ_mean, meanDocLen_def]; exact div_pos htot_pos hd'
  have hσsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  set η_diff : ℝ := invCV μ σ ^ 2 - (rIndex n i : ℝ)
  have hη_diff_pos : 0 < η_diff := sub_pos.mpr hr
  have hα₀_eq : penalizedPrecisionMLE n i μ (σ ^ 2) = (σ ^ 2 / μ) * η_diff :=
    penalizedPrecisionMLE_eq_invCV n i μ σ
  have h_icf_term :
      Real.log (((collFreq n i : ℝ) * penalizedPrecisionMLE n i μ (σ ^ 2)) / s_i) =
        -icf n i + Real.log (η_diff) - Real.log (s_i / ((d : ℝ) * σ ^ 2)) := by
    have h_alg :
        ((collFreq n i : ℝ) * penalizedPrecisionMLE n i μ (σ ^ 2)) / s_i =
          ((collFreq n i : ℝ) / (totalFreq n : ℝ)) * η_diff / (s_i / ((d : ℝ) * σ ^ 2)) := by
      rw [hα₀_eq, hμ_mean, meanDocLen_def]
      have hd_ne : (d : ℝ) ≠ 0 := hd'.ne'
      have hn_ne : (totalFreq n : ℝ) ≠ 0 := htot_pos.ne'
      have hs_ne : s_i ≠ 0 := hs_pos.ne'
      have hσ_ne : σ ^ 2 ≠ 0 := hσsq.ne'
      field_simp
    rw [h_alg, icf_def,
      Real.log_div (mul_pos (div_pos hni' htot_pos) hη_diff_pos).ne'
        (div_pos hs_pos (mul_pos hd' hσsq)).ne',
      Real.log_mul (div_pos hni' htot_pos).ne' hη_diff_pos.ne',
      ← Real.log_inv ((totalFreq n : ℝ) / (collFreq n i : ℝ)), inv_div]
  have h_nj_term : Real.log (s_i / (totalFreq n : ℝ)) = -Real.log ((totalFreq n : ℝ) / s_i) := by
    rw [← Real.log_inv, inv_div]
  have h_doc_eq : ∀ j : Fin d,
      docLogLikDiffAtMLE n i j μ (σ ^ 2) =
        -(tficf n i j - btfidf n i j +
            Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j)) -
          (docLen n j : ℝ) * Real.log ((totalFreq n : ℝ) / s_i) +
          (n i j : ℝ) * (Real.log η_diff - Real.log (s_i / ((d : ℝ) * σ ^ 2))) +
          (btf n i j : ℝ) *
            (Real.log μ + Real.log (s_i / ((d : ℝ) * σ ^ 2)) - Real.log η_diff) := by
    intro j
    rw [docLogLikDiffAtMLE_def, h_icf_term, h_nj_term, tficf_def]
    rcases Nat.eq_zero_or_pos (n i j) with h0 | hpos
    · have hb0 : btf n i j = 0 := (btf_eq_zero_iff n i j).mpr h0
      simp only [h0, hb0, btfidf_def, Nat.cast_zero, zero_mul, sub_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, Real.log_one, add_zero]
      ring
    · have hb1 : btf n i j = 1 := (btf_eq_one_iff n i j).mpr hpos
      have hk_pos : (0 : ℝ) < (n i j : ℝ) := Nat.cast_pos.mpr hpos
      have hfn : (0 : ℝ) < ((n i j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have h_btf_alg :
          (((n i j : ℝ) * s_i) / ((docFreq n i : ℝ) * penalizedPrecisionMLE n i μ (σ ^ 2))) =
            ((d : ℝ) / (docFreq n i : ℝ)) * (n i j : ℝ) * μ *
              (s_i / ((d : ℝ) * σ ^ 2)) / η_diff := by
        rw [hα₀_eq]
        have hb_ne : (docFreq n i : ℝ) ≠ 0 := hb'.ne'
        have hd_ne : (d : ℝ) ≠ 0 := hd'.ne'
        have hμ_ne : μ ≠ 0 := hμ.ne'
        have hσ_ne : σ ^ 2 ≠ 0 := hσsq.ne'
        have hη_ne : η_diff ≠ 0 := hη_diff_pos.ne'
        field_simp
      rw [h_btf_alg, btfidf_def, idf_def, hb1, Nat.cast_one, pow_one,
        Real.log_div hfn.ne' hk_pos.ne',
        Real.log_div
          (mul_pos (mul_pos (mul_pos (div_pos hd' hb') hk_pos) hμ)
            (div_pos hs_pos (mul_pos hd' hσsq))).ne' hη_diff_pos.ne',
        Real.log_mul
          (mul_pos (mul_pos (div_pos hd' hb') hk_pos) hμ).ne'
          (div_pos hs_pos (mul_pos hd' hσsq)).ne',
        Real.log_mul (mul_pos (div_pos hd' hb') hk_pos).ne' hμ.ne',
        Real.log_mul (div_pos hd' hb').ne' hk_pos.ne']
      ring
  have hsum : ∑ j : Fin d, docLogLikDiffAtMLE n i j μ (σ ^ 2) =
      -(∑ j : Fin d,
          (tficf n i j - btfidf n i j +
            Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j))) -
        (totalFreq n : ℝ) * Real.log ((totalFreq n : ℝ) / s_i) +
        (collFreq n i : ℝ) * (Real.log η_diff - Real.log (s_i / ((d : ℝ) * σ ^ 2))) +
        (docFreq n i : ℝ) *
          (Real.log μ + Real.log (s_i / ((d : ℝ) * σ ^ 2)) - Real.log η_diff) := by
    simp only [h_doc_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, totalFreq_def, collFreq_def, docFreq_def, Nat.cast_sum]
  rw [hsum]
  ring

/-- Sharp repaired Stirling-approximated expansion of the exact PLR test statistic
$\lambda_i = -2(\ell_0(\hat{\theta}) - \ell_1(\hat{\boldsymbol{\alpha}}))$ when $\mu = n / d$:
$$\begin{aligned}
  \lambda_i^{\mathrm{approx}} &=
    2 \sum_{j=1}^d \left[\mathrm{TF\text{-}ICF}(i, j) - \mathrm{BTF\text{-}IDF}(i, j) +
      \log\left(\frac{n_{ij}!}{n_{ij}^{b_{ij}}}\right)\right] \\
  &\quad + 2 n \log \frac{n}{b_i + n_{\neg i}} +
    2 (n_i - b_i) \log \frac{b_i + n_{\neg i}}{d \sigma^2} - 2 (b_i + 1) \log \mu \\
  &\quad + 2 (\eta^2 - r_i) \log(\eta^2 - r_i) + 2 r_i -
    (2 \eta^2 - 3) \log \eta^2 - \log(2\pi).
\end{aligned}$$ -/
noncomputable def plrStatExpansion (n : Fin m → Fin d → ℕ) (i : Fin m) (μ σ : ℝ) : ℝ :=
  2 * (∑ j : Fin d,
      (tficf n i j - btfidf n i j +
        Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j))) +
    2 * (totalFreq n : ℝ) *
      Real.log ((totalFreq n : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) +
    2 * ((collFreq n i : ℝ) - (docFreq n i : ℝ)) *
      Real.log (((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / ((d : ℝ) * σ ^ 2)) -
    2 * ((docFreq n i : ℝ) + 1) * Real.log μ +
    2 * (invCV μ σ ^ 2 - (rIndex n i : ℝ)) * Real.log (invCV μ σ ^ 2 - (rIndex n i : ℝ)) +
    2 * (rIndex n i : ℝ) - (2 * invCV μ σ ^ 2 - 3) * Real.log (invCV μ σ ^ 2) -
    Real.log (2 * Real.pi)

/-- Unfolding lemma for `plrStatExpansion`. -/
theorem plrStatExpansion_def (n : Fin m → Fin d → ℕ) (i : Fin m) (μ σ : ℝ) :
    plrStatExpansion n i μ σ =
      2 * (∑ j : Fin d,
          (tficf n i j - btfidf n i j +
            Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j))) +
        2 * (totalFreq n : ℝ) *
          Real.log ((totalFreq n : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) +
        2 * ((collFreq n i : ℝ) - (docFreq n i : ℝ)) *
          Real.log (((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / ((d : ℝ) * σ ^ 2)) -
        2 * ((docFreq n i : ℝ) + 1) * Real.log μ +
        2 * (invCV μ σ ^ 2 - (rIndex n i : ℝ)) * Real.log (invCV μ σ ^ 2 - (rIndex n i : ℝ)) +
        2 * (rIndex n i : ℝ) - (2 * invCV μ σ ^ 2 - 3) * Real.log (invCV μ σ ^ 2) -
        Real.log (2 * Real.pi) := by
  rfl

private lemma mu_pos_of_meanDocLen (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ : ℝ} (hd : 0 < d) (hμ_mean : μ = meanDocLen n)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i) :
    0 < μ := by
  have hni : 0 < collFreq n i := (docFreq_pos_iff_collFreq_pos n i).mp hb
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have htot_eq : (totalFreq n : ℝ) = (collFreq n i : ℝ) + (compCollFreq n i : ℝ) := by
    exact_mod_cast (collFreq_add_compCollFreq n i).symm
  have htot_pos : 0 < (totalFreq n : ℝ) := by
    have : (0 : ℝ) < (collFreq n i : ℝ) := Nat.cast_pos.mpr hni
    have : (0 : ℝ) < (compCollFreq n i : ℝ) := Nat.cast_pos.mpr hnc
    linarith
  rw [hμ_mean, meanDocLen_def]
  exact div_pos htot_pos hd'

/-- Exact remainder formula for the repaired PLR test statistic expansion: the difference
`plrStat - plrStatExpansion` equals minus twice the Stirling remainder of $\log \Gamma(\eta^2)$. -/
theorem plrStat_sub_plrStatExpansion_eq (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σ : ℝ} (hd : 0 < d) (hμ_mean : μ = meanDocLen n) (hσ : 0 < σ)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hr : (rIndex n i : ℝ) < invCV μ σ ^ 2) :
    plrStat n i μ (σ ^ 2) - plrStatExpansion n i μ σ =
      -2 * (Real.log (Real.Gamma (invCV μ σ ^ 2)) - stirlingApproxLogGamma (invCV μ σ ^ 2)) := by
  have hμ : 0 < μ := mu_pos_of_meanDocLen n i hd hμ_mean hb hnc
  have hσsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hη_sq : μ ^ 2 / σ ^ 2 = invCV μ σ ^ 2 := by rw [invCV_def, div_pow]
  have hα₀ : 0 < penalizedPrecisionMLE n i μ (σ ^ 2) :=
    (penalizedPrecisionMLE_pos_iff n i hμ hσsq).mpr (by rwa [hη_sq])
  have hpen := log_gammaPenaltyPDF_at_mle_sub_approx_eq n i hμ hσ hr
  have hsqrt : Real.log (Real.sqrt (2 * Real.pi)) = Real.log (2 * Real.pi) / 2 :=
    Real.log_sqrt (by positivity)
  have hr_eq : (rIndex n i : ℝ) = (collFreq n i : ℝ) - (docFreq n i : ℝ) + 1 :=
    rIndex_cast_eq n i
  rw [plrStat_eq_exact n i hb hnc hα₀,
    neg_two_mul_sum_docLogLikDiffAtMLE_eq n i hd hμ_mean hσ hb hnc hr,
    plrStatExpansion_def]
  have hlog_pen :
      Real.log (gammaPenaltyPDF μ (σ ^ 2) (penalizedPrecisionMLE n i μ (σ ^ 2))) =
        logGammaPenaltyApprox n i μ σ -
          (Real.log (Real.Gamma (invCV μ σ ^ 2)) - stirlingApproxLogGamma (invCV μ σ ^ 2)) := by
    linarith
  rw [hlog_pen, logGammaPenaltyApprox_def, hsqrt]
  linear_combination 2 * hr_eq * Real.log (invCV μ σ ^ 2 - (rIndex n i : ℝ))

/-- Explicit uniform error bound for the repaired PLR expansion: for $\mu = n / d$, $\sigma > 0$,
and $\eta^2 > r_i$,
$|\lambda_i - \lambda_i^{\mathrm{approx}}| \le 4 / \eta^2$. -/
theorem abs_plrStat_sub_plrStatExpansion_le (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σ : ℝ} (hd : 0 < d) (hμ_mean : μ = meanDocLen n) (hσ : 0 < σ)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hr : (rIndex n i : ℝ) < invCV μ σ ^ 2) :
    |plrStat n i μ (σ ^ 2) - plrStatExpansion n i μ σ| ≤ 4 / invCV μ σ ^ 2 := by
  have hμ : 0 < μ := mu_pos_of_meanDocLen n i hd hμ_mean hb hnc
  have hη_pos : 0 < invCV μ σ ^ 2 := by rw [invCV_def]; exact pow_pos (div_pos hμ hσ) 2
  have hst := abs_log_Gamma_sub_stirlingApproxLogGamma_le hη_pos
  rw [plrStat_sub_plrStatExpansion_eq n i hd hμ_mean hσ hb hnc hr, abs_mul,
    show |(-2 : ℝ)| = 2 by norm_num]
  calc
    2 * |Real.log (Real.Gamma (invCV μ σ ^ 2)) - stirlingApproxLogGamma (invCV μ σ ^ 2)| ≤
        2 * (2 / invCV μ σ ^ 2) := mul_le_mul_of_nonneg_left hst (by norm_num)
    _ = 4 / invCV μ σ ^ 2 := by ring

/-- As $\sigma \to 0^+$ with $\mu = n / d$, the Stirling approximation error
`plrStat - plrStatExpansion` converges to `0`. -/
theorem tendsto_plrStat_sub_plrStatExpansion_zero (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ : ℝ} (hd : 0 < d) (hμ_mean : μ = meanDocLen n)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i) :
    Tendsto (fun σ : ℝ ↦ plrStat n i μ (σ ^ 2) - plrStatExpansion n i μ σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hμ : 0 < μ := mu_pos_of_meanDocLen n i hd hμ_mean hb hnc
  have hη_atTop : Tendsto (fun σ : ℝ ↦ invCV μ σ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h_eq : (fun σ : ℝ ↦ invCV μ σ) = fun σ : ℝ ↦ μ * σ⁻¹ := by
      ext σ; rw [invCV_def, div_eq_mul_inv]
    rw [h_eq]
    exact Filter.Tendsto.const_mul_atTop hμ tendsto_inv_nhdsGT_zero
  have hηsq_atTop : Tendsto (fun σ : ℝ ↦ invCV μ σ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hη_atTop
  have h_bound : Tendsto (fun σ : ℝ ↦ 4 / invCV μ σ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.div_atTop hηsq_atTop
  refine squeeze_zero_norm' ?_ h_bound
  filter_upwards [self_mem_nhdsWithin,
    hηsq_atTop.eventually_gt_atTop (rIndex n i : ℝ)] with σ hσ hr
  rw [Real.norm_eq_abs]
  exact abs_plrStat_sub_plrStatExpansion_le n i hd hμ_mean hσ hb hnc hr

/-- Single-penalty PLR expansion matching the displayed formula in the source text:
$$\begin{aligned}
  \lambda_i^{\mathrm{paper}} &=
    2 \sum_{j=1}^d \left[\mathrm{TF\text{-}ICF}(i, j) - \mathrm{BTF\text{-}IDF}(i, j) +
      \log\left(\frac{n_{ij}!}{n_{ij}^{b_{ij}}}\right)\right] \\
  &\quad + 2 n \log \frac{n}{b_i + n_{\neg i}} +
    2 (n_i - b_i) \log \frac{b_i + n_{\neg i}}{d \sigma^2} - (2 b_i + 1) \log \mu \\
  &\quad + (\eta^2 - 2 r_i + 1) \log(\eta^2 - r_i) + r_i -
    \left(\eta^2 - \tfrac{3}{2}\right) \log \eta^2 - \log \sqrt{2\pi}.
\end{aligned}$$ -/
noncomputable def paperPlrExpansion (n : Fin m → Fin d → ℕ) (i : Fin m) (μ σ : ℝ) : ℝ :=
  2 * (∑ j : Fin d,
      (tficf n i j - btfidf n i j +
        Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j))) +
    2 * (totalFreq n : ℝ) *
      Real.log ((totalFreq n : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) +
    2 * ((collFreq n i : ℝ) - (docFreq n i : ℝ)) *
      Real.log (((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / ((d : ℝ) * σ ^ 2)) -
    (2 * (docFreq n i : ℝ) + 1) * Real.log μ +
    (invCV μ σ ^ 2 - 2 * (rIndex n i : ℝ) + 1) *
      Real.log (invCV μ σ ^ 2 - (rIndex n i : ℝ)) +
    (rIndex n i : ℝ) - (invCV μ σ ^ 2 - 3 / 2) * Real.log (invCV μ σ ^ 2) -
    Real.log (Real.sqrt (2 * Real.pi))

/-- Unfolding lemma for `paperPlrExpansion`. -/
theorem paperPlrExpansion_def (n : Fin m → Fin d → ℕ) (i : Fin m) (μ σ : ℝ) :
    paperPlrExpansion n i μ σ =
      2 * (∑ j : Fin d,
          (tficf n i j - btfidf n i j +
            Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j))) +
        2 * (totalFreq n : ℝ) *
          Real.log ((totalFreq n : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) +
        2 * ((collFreq n i : ℝ) - (docFreq n i : ℝ)) *
          Real.log (((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / ((d : ℝ) * σ ^ 2)) -
        (2 * (docFreq n i : ℝ) + 1) * Real.log μ +
        (invCV μ σ ^ 2 - 2 * (rIndex n i : ℝ) + 1) *
          Real.log (invCV μ σ ^ 2 - (rIndex n i : ℝ)) +
        (rIndex n i : ℝ) - (invCV μ σ ^ 2 - 3 / 2) * Real.log (invCV μ σ ^ 2) -
        Real.log (Real.sqrt (2 * Real.pi)) := by
  rfl

/-- Exact error bound between `paperUnscaledPlrStat` and `paperPlrExpansion`: for $\mu = n / d$,
$\sigma > 0$, and $\eta^2 > r_i$,
$|\lambda_i^{\mathrm{paper,exact}} - \lambda_i^{\mathrm{paper}}| \le 2 / \eta^2$. -/
theorem abs_paperUnscaledPlrStat_sub_paperPlrExpansion_le (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σ : ℝ} (hd : 0 < d) (hμ_mean : μ = meanDocLen n) (hσ : 0 < σ)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hr : (rIndex n i : ℝ) < invCV μ σ ^ 2) :
    |paperUnscaledPlrStat n i μ (σ ^ 2) - paperPlrExpansion n i μ σ| ≤
      2 / invCV μ σ ^ 2 := by
  have hμ : 0 < μ := mu_pos_of_meanDocLen n i hd hμ_mean hb hnc
  have hσsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hη_sq : μ ^ 2 / σ ^ 2 = invCV μ σ ^ 2 := by rw [invCV_def, div_pow]
  have hα₀ : 0 < penalizedPrecisionMLE n i μ (σ ^ 2) :=
    (penalizedPrecisionMLE_pos_iff n i hμ hσsq).mpr (by rwa [hη_sq])
  have hr_eq : (rIndex n i : ℝ) = (collFreq n i : ℝ) - (docFreq n i : ℝ) + 1 :=
    rIndex_cast_eq n i
  have hdiff_eq :
      paperUnscaledPlrStat n i μ (σ ^ 2) - paperPlrExpansion n i μ σ =
        Real.log (gammaPenaltyPDF μ (σ ^ 2) (penalizedPrecisionMLE n i μ (σ ^ 2))) -
          logGammaPenaltyApprox n i μ σ := by
    rw [paperUnscaledPlrStat_eq_exact n i hb hnc hα₀,
      neg_two_mul_sum_docLogLikDiffAtMLE_eq n i hd hμ_mean hσ hb hnc hr,
      paperPlrExpansion_def, logGammaPenaltyApprox_def]
    linear_combination 2 * hr_eq * Real.log (invCV μ σ ^ 2 - (rIndex n i : ℝ))
  rw [hdiff_eq]
  exact abs_log_gammaPenaltyPDF_at_mle_sub_approx_le n i hμ hσ hr

/-- In the Stirling regime $\sigma \to 0^+$ with $\mu = n / d$, the omitted second copy of
$\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$ causes `plrStat - paperPlrExpansion` to diverge to
$+\infty$, refuting the unscaled-penalty approximation for `plrStat`. -/
theorem tendsto_plrStat_sub_paperPlrExpansion_atTop (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ : ℝ} (hd : 0 < d) (hμ_mean : μ = meanDocLen n)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i) :
    Tendsto (fun σ : ℝ ↦ plrStat n i μ (σ ^ 2) - paperPlrExpansion n i μ σ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hμ : 0 < μ := mu_pos_of_meanDocLen n i hd hμ_mean hb hnc
  have hs_ne : (docFreq n i : ℝ) + (compCollFreq n i : ℝ) ≠ 0 :=
    (add_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hnc)).ne'
  have hη_atTop : Tendsto (fun σ : ℝ ↦ invCV μ σ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h_eq : (fun σ : ℝ ↦ invCV μ σ) = fun σ : ℝ ↦ μ * σ⁻¹ := by
      ext σ; rw [invCV_def, div_eq_mul_inv]
    rw [h_eq]
    exact Filter.Tendsto.const_mul_atTop hμ tendsto_inv_nhdsGT_zero
  have hηsq_atTop : Tendsto (fun σ : ℝ ↦ invCV μ σ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hη_atTop
  have h_lower : ∀ᶠ σ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Real.log (gammaPenaltyPDF μ (σ ^ 2) (penalizedPrecisionMLE n i μ (σ ^ 2))) + (-1) ≤
        plrStat n i μ (σ ^ 2) - paperPlrExpansion n i μ σ := by
    filter_upwards [self_mem_nhdsWithin,
      hηsq_atTop.eventually_gt_atTop (rIndex n i : ℝ),
      hηsq_atTop.eventually_gt_atTop (2 : ℝ)] with σ hσ hr hz2
    have hrel := plrStat_eq_paperUnscaledPlrStat_add_log_penalty n i μ (σ ^ 2) hs_ne
    have herr := abs_paperUnscaledPlrStat_sub_paperPlrExpansion_le n i hd hμ_mean hσ hb hnc hr
    have h2z_le1 : 2 / invCV μ σ ^ 2 ≤ 1 := (div_le_one (by linarith)).mpr hz2.le
    have h1 := neg_le_of_abs_le herr
    linarith
  exact tendsto_atTop_mono' _ h_lower
    (tendsto_atTop_add_const_right _ _ (tendsto_log_gammaPenaltyPDF_at_mle_atTop n i hμ))

/-- When term `i` appears in document `j` ($n_{ij} \ge 1$), the factorial term
$\log(n_{ij}! / n_{ij}^{b_{ij}})$ reduces to $\log((n_{ij} - 1)!)$. -/
theorem log_factorial_div_pow_btf_eq_of_pos (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d)
    (hpos : 0 < n i j) :
    Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j) =
      Real.log (((n i j - 1).factorial : ℝ)) := by
  have hb1 : btf n i j = 1 := (btf_eq_one_iff n i j).mpr hpos
  rw [hb1, pow_one]
  cases hk : n i j with
  | zero => omega
  | succ k =>
    have hsucc : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_left₀ _ hsucc]

/-- Whenever $n_{ij} \le 1$, the factorial term $\log(n_{ij}! / n_{ij}^{b_{ij}})$ vanishes. -/
theorem log_factorial_div_pow_btf_eq_zero_of_le_one (n : Fin m → Fin d → ℕ) (i : Fin m)
    (j : Fin d) (hle : n i j ≤ 1) :
    Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j) = 0 := by
  rcases Nat.eq_zero_or_pos (n i j) with h0 | hpos
  · have hb0 : btf n i j = 0 := (btf_eq_zero_iff n i j).mpr h0
    simp [h0, hb0]
  · have h1 : n i j = 1 := by omega
    rw [log_factorial_div_pow_btf_eq_of_pos n i j hpos, h1]
    simp

/-- If $\sigma > \mu > 0$, then $\eta^2 - r_i < 0$ for every collection and term, independent of
$n_i$ and $b_i$. -/
theorem invCV_sq_sub_rIndex_neg_of_lt (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σ : ℝ} (hμ : 0 < μ) (hlt : μ < σ) :
    invCV μ σ ^ 2 - (rIndex n i : ℝ) < 0 := by
  have hσ : 0 < σ := hμ.trans hlt
  have hη_lt1 : invCV μ σ < 1 := by rw [invCV_def, div_lt_one hσ]; exact hlt
  have hη_nonneg : 0 ≤ invCV μ σ := by rw [invCV_def]; positivity
  have hsq_lt1 : invCV μ σ ^ 2 < 1 := by nlinarith
  have hr_ge1 : (1 : ℝ) ≤ (rIndex n i : ℝ) := Nat.one_le_cast.mpr (rIndex_pos n i)
  linarith

/-- Setting $\sigma = 1$ guarantees $\eta^2 - r_i > 0$ whenever term `i` appears in at least one
document ($b_i > 0$) and its collection frequency satisfies $n_i < \mu^2$. -/
theorem invCV_sq_sub_rIndex_pos_of_sigma_eq_one (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ : ℝ} (hb : 0 < docFreq n i) (hni : (collFreq n i : ℝ) < μ ^ 2) :
    0 < invCV μ 1 ^ 2 - (rIndex n i : ℝ) := by
  have hb' : (1 : ℝ) ≤ (docFreq n i : ℝ) := Nat.one_le_cast.mpr hb
  rw [invCV_def, div_one, rIndex_cast_eq]
  linarith

end PLRStatisticAndDecomposition

end Papers.arxiv_2604_00672
