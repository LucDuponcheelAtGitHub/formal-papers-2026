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

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2604_00672.LikelihoodRatioTest
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PLR-Motivated Term-Weighting Scheme and Intended-Domain Verification

This module formalizes the document-level burstiness score $\lambda_{ij}$ and the sigmoid
term-weighting scheme $\mathcal{S}(\lambda_{ij}) = \mathrm{sigmoid}(\lambda_{ij})$ from Section 6.2
of Ahmed, Sheridan, McIsaac, and Farooque (`arXiv:2604.00672v2`), proves its additive
collection-level decomposition, and verifies joint satisfiability of all model hypotheses and the
strict penalty-factor discrepancy on an explicit non-degenerate bursty corpus.

## Main declarations

* `Papers.arxiv_2604_00672.docPlrComponent` and
  `two_mul_sum_docPlrComponent_sub_eq_paperPlrExpansion`: document-level score $\lambda_{ij}$
  with $\max(1, \eta^2 - r_i)$ clamping and exact collection-sum identity
  $2 \sum_{j=1}^d \lambda_{ij} - \log \sqrt{2\pi} = \lambda_i^{\mathrm{paper}}$ when
  $\eta^2 - r_i \ge 1$.
* `Papers.arxiv_2604_00672.repairedDocPlrComponent` and
  `two_mul_sum_repairedDocPlrComponent_sub_eq_plrStatExpansion`: analogous document-level
  decomposition for the repaired statistic expansion $\lambda_i^{\mathrm{approx}}$.
* `Papers.arxiv_2604_00672.plrSigmoidWeight`, `plrSigmoidWeight_eq_formula`,
  `plrSigmoidWeight_mem_Ioo`, and `plrSigmoidWeight_nonneg`: sigmoid term-weighting scheme
  $\mathcal{S}(\lambda_{ij}) \in (0, 1)$ defined via `Real.sigmoid`.
* `Papers.arxiv_2604_00672.burstyCorpus`, `burstyCorpus_assumptions`, and
  `plrStat_ne_paperUnscaledPlrStat_burstyCorpus`: concrete 4-document bursty corpus jointly
  satisfying all model hypotheses and witnessing the strict inequality between `plrStat` and
  `paperUnscaledPlrStat`.

## Source correspondence

* Section 5.2: clamping $\max(1, \eta^2 - r_i)$ when
  $\eta^2 - r_i \le 1$.
* Section 6.2 (`\label{subsec:numerical-real}`, Eq. `\label{eq:lambda-ij}`): document-level
  component $\lambda_{ij}$, additive relation
  $\lambda_i \approx 2 \sum_{j=1}^d \lambda_{ij} - \log \sqrt{2\pi}$, and sigmoid transformation
  $\mathcal{S}(\lambda_{ij}) = 1 / (1 + e^{-\lambda_{ij}})$.
* Appendix A.3: vanishing of the clamped logarithmic term
  whenever $\eta^2 - r_i \le 1$.

## Formalization Notes

Concrete counterexamples on `burstyCorpus` (satisfying $d = 4 > 0$, $m = 2 > 0$, $b_{\neg 0} = d$,
$0 < b_0 < n_0$, and $\mu = n / d = 3$) are proved for:
1. the transposed base/exponent expressions
   $n_{\neg 0,0}^{\alpha_{\neg 0}} + O(1 / \alpha_{\neg 0})$ and
   $n_0^{\alpha_{0,0}} + O(1 / \alpha_{0,0})$ in Section 4.1
   (`not_isBigO_burstyCorpus_swapped_pow`);
2. the unnegated inequality $\mu^2 / \sigma^2 > b_0 - n_0 - 1$ written in Section 4.4
   (`penalizedPrecisionMLE_burstyCorpus_neg_despite_unnegated_bound`); and
3. the omitted factor of `2` on $\log f(\hat{\alpha}_{0,0}; \mu, \sigma^2)$ in Section 5.2, both at
   $(\mu, \sigma) = (3, 1)$ (`plrStat_ne_paperUnscaledPlrStat_burstyCorpus`) and in the Stirling
   limit $\sigma \to 0^+$ (`tendsto_plrStat_sub_paperPlrExpansion_burstyCorpus_atTop`).
-/

public section

namespace Papers.arxiv_2604_00672

open Asymptotics Filter Topology

section TermWeightingScheme

variable {m d : ℕ}

/-- Document-level burstiness score $\lambda_{ij}$ with $\max(1, \eta^2 - r_i)$ clamping inside
the precision logarithm:
$$\begin{aligned}
  \lambda_{ij} &= \mathrm{TF\text{-}ICF}(i, j) - \mathrm{BTF\text{-}IDF}(i, j) +
    \log\left(\frac{n_{ij}!}{n_{ij}^{b_{ij}}}\right) \\
  &\quad + (n_{ij} - b_{ij}) \log \frac{b_i + n_{\neg i}}{d \sigma^2} +
    n_j \log \frac{n}{b_i + n_{\neg i}} - \left(b_{ij} + \frac{1}{2d}\right) \log \mu \\
  &\quad + \frac{1}{2d} \Big((\eta^2 - 2 r_i + 1) \log(\max(1, \eta^2 - r_i)) -
    \left(\eta^2 - \tfrac{3}{2}\right) \log \eta^2 + r_i\Big).
\end{aligned}$$ -/
noncomputable def docPlrComponent (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d)
    (μ σ : ℝ) : ℝ :=
  tficf n i j - btfidf n i j +
    Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j) +
    ((n i j : ℝ) - (btf n i j : ℝ)) *
      Real.log (((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / ((d : ℝ) * σ ^ 2)) +
    (docLen n j : ℝ) *
      Real.log ((totalFreq n : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) -
    ((btf n i j : ℝ) + 1 / (2 * (d : ℝ))) * Real.log μ +
    (1 / (2 * (d : ℝ))) *
      ((invCV μ σ ^ 2 - 2 * (rIndex n i : ℝ) + 1) *
          Real.log (max 1 (invCV μ σ ^ 2 - (rIndex n i : ℝ))) -
        (invCV μ σ ^ 2 - 3 / 2) * Real.log (invCV μ σ ^ 2) +
        (rIndex n i : ℝ))

/-- Unfolding lemma for `docPlrComponent`. -/
theorem docPlrComponent_def (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) (μ σ : ℝ) :
    docPlrComponent n i j μ σ =
      tficf n i j - btfidf n i j +
        Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j) +
        ((n i j : ℝ) - (btf n i j : ℝ)) *
          Real.log (((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / ((d : ℝ) * σ ^ 2)) +
        (docLen n j : ℝ) *
          Real.log ((totalFreq n : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) -
        ((btf n i j : ℝ) + 1 / (2 * (d : ℝ))) * Real.log μ +
        (1 / (2 * (d : ℝ))) *
          ((invCV μ σ ^ 2 - 2 * (rIndex n i : ℝ) + 1) *
              Real.log (max 1 (invCV μ σ ^ 2 - (rIndex n i : ℝ))) -
            (invCV μ σ ^ 2 - 3 / 2) * Real.log (invCV μ σ ^ 2) +
            (rIndex n i : ℝ)) := by
  rfl

/-- Whenever $\eta^2 - r_i \le 1$, the clamped logarithmic term
$(\eta^2 - 2 r_i + 1) \log(\max(1, \eta^2 - r_i))$ evaluates to zero. -/
theorem clamped_log_term_eq_zero_of_le_one (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σ : ℝ} (hle : invCV μ σ ^ 2 - (rIndex n i : ℝ) ≤ 1) :
    (invCV μ σ ^ 2 - 2 * (rIndex n i : ℝ) + 1) *
        Real.log (max 1 (invCV μ σ ^ 2 - (rIndex n i : ℝ))) = 0 := by
  rw [max_eq_left hle, Real.log_one, mul_zero]

/-- When $d > 0$ and $\eta^2 - r_i \ge 1$, summing `docPlrComponent` across all documents
recovers `paperPlrExpansion` via $2 \sum_{j=1}^d \lambda_{ij} - \log \sqrt{2\pi}$. -/
theorem two_mul_sum_docPlrComponent_sub_eq_paperPlrExpansion (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σ : ℝ} (hd : 0 < d) (hge : 1 ≤ invCV μ σ ^ 2 - (rIndex n i : ℝ)) :
    2 * (∑ j : Fin d, docPlrComponent n i j μ σ) - Real.log (Real.sqrt (2 * Real.pi)) =
      paperPlrExpansion n i μ σ := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [docPlrComponent_def, paperPlrExpansion_def, max_eq_right hge,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    collFreq_def, docFreq_def, totalFreq_def, Nat.cast_sum]
  field_simp
  ring

/-- Repaired document-level burstiness component matching the true PLR statistic expansion
`plrStatExpansion` (incorporating the factor of `2` on the gamma precision penalty). -/
noncomputable def repairedDocPlrComponent (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d)
    (μ σ : ℝ) : ℝ :=
  tficf n i j - btfidf n i j +
    Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j) +
    ((n i j : ℝ) - (btf n i j : ℝ)) *
      Real.log (((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / ((d : ℝ) * σ ^ 2)) +
    (docLen n j : ℝ) *
      Real.log ((totalFreq n : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) -
    ((btf n i j : ℝ) + 1 / (d : ℝ)) * Real.log μ +
    (1 / (2 * (d : ℝ))) *
      (2 * (invCV μ σ ^ 2 - (rIndex n i : ℝ)) *
          Real.log (max 1 (invCV μ σ ^ 2 - (rIndex n i : ℝ))) -
        (2 * invCV μ σ ^ 2 - 3) * Real.log (invCV μ σ ^ 2) +
        2 * (rIndex n i : ℝ))

/-- Unfolding lemma for `repairedDocPlrComponent`. -/
theorem repairedDocPlrComponent_def (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) (μ σ : ℝ) :
    repairedDocPlrComponent n i j μ σ =
      tficf n i j - btfidf n i j +
        Real.log (((n i j).factorial : ℝ) / (n i j : ℝ) ^ btf n i j) +
        ((n i j : ℝ) - (btf n i j : ℝ)) *
          Real.log (((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / ((d : ℝ) * σ ^ 2)) +
        (docLen n j : ℝ) *
          Real.log ((totalFreq n : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) -
        ((btf n i j : ℝ) + 1 / (d : ℝ)) * Real.log μ +
        (1 / (2 * (d : ℝ))) *
          (2 * (invCV μ σ ^ 2 - (rIndex n i : ℝ)) *
              Real.log (max 1 (invCV μ σ ^ 2 - (rIndex n i : ℝ))) -
            (2 * invCV μ σ ^ 2 - 3) * Real.log (invCV μ σ ^ 2) +
            2 * (rIndex n i : ℝ)) := by
  rfl

/-- When $d > 0$ and $\eta^2 - r_i \ge 1$, summing `repairedDocPlrComponent` across all documents
recovers `plrStatExpansion` via $2 \sum_{j=1}^d \tilde{\lambda}_{ij} - \log(2\pi)$. -/
theorem two_mul_sum_repairedDocPlrComponent_sub_eq_plrStatExpansion
    (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σ : ℝ} (hd : 0 < d) (hge : 1 ≤ invCV μ σ ^ 2 - (rIndex n i : ℝ)) :
    2 * (∑ j : Fin d, repairedDocPlrComponent n i j μ σ) - Real.log (2 * Real.pi) =
      plrStatExpansion n i μ σ := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [repairedDocPlrComponent_def, plrStatExpansion_def, max_eq_right hge,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    collFreq_def, docFreq_def, totalFreq_def, Nat.cast_sum]
  field_simp
  ring

/-- PLR-motivated term-weighting scheme $\mathcal{S}(\lambda_{ij}) = \mathrm{sigmoid}(\lambda_{ij})$
mapping document-level burstiness scores into the open unit interval $(0, 1)$. -/
noncomputable def plrSigmoidWeight (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d)
    (μ σ : ℝ) : ℝ :=
  Real.sigmoid (docPlrComponent n i j μ σ)

/-- Unfolding lemma for `plrSigmoidWeight`. -/
theorem plrSigmoidWeight_def (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) (μ σ : ℝ) :
    plrSigmoidWeight n i j μ σ = Real.sigmoid (docPlrComponent n i j μ σ) := by
  rfl

/-- Explicit logistic expression $\mathcal{S}(\lambda_{ij}) = 1 / (1 + e^{-\lambda_{ij}})$. -/
theorem plrSigmoidWeight_eq_formula (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) (μ σ : ℝ) :
    plrSigmoidWeight n i j μ σ = 1 / (1 + Real.exp (-docPlrComponent n i j μ σ)) := by
  rw [plrSigmoidWeight_def, Real.sigmoid_def, one_div]

/-- Every `plrSigmoidWeight` score lies strictly in the open unit interval $(0, 1)$. -/
theorem plrSigmoidWeight_mem_Ioo (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) (μ σ : ℝ) :
    plrSigmoidWeight n i j μ σ ∈ Set.Ioo (0 : ℝ) 1 := by
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- `plrSigmoidWeight` is always nonnegative, satisfying the definition of a term-weighting
scheme. -/
theorem plrSigmoidWeight_nonneg (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) (μ σ : ℝ) :
    0 ≤ plrSigmoidWeight n i j μ σ := by
  exact Real.sigmoid_nonneg _

/-- Order preservation: `plrSigmoidWeight` orders term-document pairs identically to
`docPlrComponent`. -/
theorem plrSigmoidWeight_le_iff (n : Fin m → Fin d → ℕ) (i₁ i₂ : Fin m) (j₁ j₂ : Fin d)
    (μ σ : ℝ) :
    plrSigmoidWeight n i₁ j₁ μ σ ≤ plrSigmoidWeight n i₂ j₂ μ σ ↔
      docPlrComponent n i₁ j₁ μ σ ≤ docPlrComponent n i₂ j₂ μ σ := by
  exact Real.sigmoid_le_iff

end TermWeightingScheme

section IntendedDomainAndCounterexample

/-- Concrete 2-term, 4-document collection of uniform document length `3` in which target term `0`
exhibits word burstiness (`2` occurrences in document `0`, `1` in document `1`, and `0` in
documents `2` and `3`), while complement term `1` appears in every document. -/
@[expose] def burstyCorpus (i : Fin 2) (j : Fin 4) : ℕ :=
  if i = 0 then
    match j.val with
    | 0 => 2
    | 1 => 1
    | _ => 0
  else
    match j.val with
    | 0 => 1
    | 1 => 2
    | _ => 3

/-- Exact summary statistics of `burstyCorpus` for target term `0`. -/
theorem burstyCorpus_counts :
    docFreq burstyCorpus 0 = 2 ∧
      collFreq burstyCorpus 0 = 3 ∧
      compDocFreq burstyCorpus 0 = 4 ∧
      compCollFreq burstyCorpus 0 = 9 ∧
      totalFreq burstyCorpus = 12 ∧
      rIndex burstyCorpus 0 = 2 := by
  decide

/-- Mean document length of `burstyCorpus` equals `3`. -/
theorem burstyCorpus_meanDocLen : meanDocLen burstyCorpus = 3 := by
  rw [meanDocLen_def, burstyCorpus_counts.2.2.2.2.1]
  norm_num

/-- Joint satisfiability of all standing and local hypotheses of the penalized beta-binomial
model and PLR test statistic on `burstyCorpus` at $(\mu, \sigma) = (3, 1)$:
$d > 0$, $b_{\neg 0} = d$, $0 < b_0 < n_0$, $0 < n_{\neg 0}$, $\mu = \bar{n} > 0$, $\sigma > 0$,
$\eta^2 - r_0 \ge 1$, and $\hat{\alpha}_{0,0} > 0$. -/
theorem burstyCorpus_assumptions :
    0 < (4 : ℕ) ∧
      compDocFreq burstyCorpus 0 = 4 ∧
      0 < docFreq burstyCorpus 0 ∧
      docFreq burstyCorpus 0 < collFreq burstyCorpus 0 ∧
      0 < compCollFreq burstyCorpus 0 ∧
      (3 : ℝ) = meanDocLen burstyCorpus ∧
      1 ≤ invCV (3 : ℝ) 1 ^ 2 - (rIndex burstyCorpus 0 : ℝ) ∧
      0 < penalizedPrecisionMLE burstyCorpus 0 3 (1 ^ 2) := by
  have hc := burstyCorpus_counts
  refine ⟨by omega, hc.2.2.1, by omega, by omega, by omega, burstyCorpus_meanDocLen.symm, ?_, ?_⟩
  · rw [invCV_def, hc.2.2.2.2.2]
    norm_num
  · rw [penalizedPrecisionMLE_def, hc.1, hc.2.1]
    norm_num

/-- Counterexample on document `0` of `burstyCorpus` to the transposed base/exponent prose
expressions $n_{\neg 0,0}^z + O(1 / z)$ and $n_0^z + O(1 / z)$. -/
theorem not_isBigO_burstyCorpus_swapped_pow :
    (¬ ((fun z : ℝ ↦
        Real.Gamma ((compCount burstyCorpus 0 0 : ℝ) + z) / Real.Gamma z -
          (compCount burstyCorpus 0 0 : ℝ) ^ z) =O[atTop] (fun z : ℝ ↦ 1 / z))) ∧
    (¬ ((fun z : ℝ ↦
        Real.Gamma ((docLen burstyCorpus 0 : ℝ) + z) / Real.Gamma z -
          (docLen burstyCorpus 0 : ℝ) ^ z) =O[atTop] (fun z : ℝ ↦ 1 / z))) := by
  have hc : 1 ≤ compCount burstyCorpus 0 0 := by decide
  have hd : 1 ≤ docLen burstyCorpus 0 := by decide
  exact ⟨not_isBigO_gamma_quotient_swapped_pow hc, not_isBigO_gamma_quotient_swapped_pow hd⟩

/-- Counterexample on `burstyCorpus` with $\mu = \bar{n} = 3 > 0$ and $\sigma^2 = 9 > 0$: the
unnegated prose inequality $\mu^2 / \sigma^2 > b_0 - n_0 - 1$ holds ($1 > -2$), yet the penalized
precision estimate $\hat{\alpha}_{0,0} = -3$ is strictly negative (confirming that positivity
requires $\mu^2 / \sigma^2 > n_0 - b_0 + 1 = r_0$, as in `penalizedPrecisionMLE_pos_iff`). -/
theorem penalizedPrecisionMLE_burstyCorpus_neg_despite_unnegated_bound :
    (3 : ℝ) = meanDocLen burstyCorpus ∧
      (docFreq burstyCorpus 0 : ℝ) - (collFreq burstyCorpus 0 : ℝ) - 1 < (3 : ℝ) ^ 2 / 9 ∧
      penalizedPrecisionMLE burstyCorpus 0 3 9 < 0 := by
  have hc := burstyCorpus_counts
  refine ⟨burstyCorpus_meanDocLen.symm, ?_, ?_⟩
  · rw [hc.1, hc.2.1]
    norm_num
  · rw [penalizedPrecisionMLE_def, hc.1, hc.2.1]
    norm_num

/-- At $(\mu, \sigma) = (3, 1)$, the gamma precision penalty density evaluated at
$\hat{\alpha}_{0,0} = 7 / 3$ on `burstyCorpus` is strictly less than `1`, so its logarithm is
strictly negative. -/
theorem log_gammaPenaltyPDF_burstyCorpus_neg :
    Real.log (gammaPenaltyPDF 3 (1 ^ 2) (penalizedPrecisionMLE burstyCorpus 0 3 (1 ^ 2))) < 0 := by
  have hc := burstyCorpus_counts
  have hα₀_val : penalizedPrecisionMLE burstyCorpus 0 3 (1 ^ 2) = 7 / 3 := by
    rw [penalizedPrecisionMLE_def, hc.1, hc.2.1]
    norm_num
  have hpos : 0 < gammaPenaltyPDF 3 (1 ^ 2) (7 / 3) :=
    gammaPenaltyPDF_pos (by norm_num) (by norm_num) (by norm_num)
  rw [hα₀_val]
  refine Real.log_neg hpos ?_
  rw [gammaPenaltyPDF_eq_formula 3 (1 ^ 2) (by norm_num : (0 : ℝ) ≤ 7 / 3)]
  have h9 : (3 : ℝ) ^ 2 / (1 : ℝ) ^ 2 = (9 : ℕ) := by norm_num
  have h8 : (3 : ℝ) ^ 2 / (1 : ℝ) ^ 2 - 1 = (8 : ℕ) := by norm_num
  have hrate : (3 : ℝ) / (1 : ℝ) ^ 2 = 3 := by norm_num
  have hexp_arg : -((3 : ℝ) * (7 / 3)) = -7 := by norm_num
  rw [h8, h9, hrate, hexp_arg, Real.rpow_natCast, Real.rpow_natCast,
    show ((9 : ℕ) : ℝ) = (8 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial, Real.exp_neg]
  have hexp_sum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7) 9
  have hexp_gt : (3 : ℝ) ^ 9 / ((8 : ℕ).factorial : ℝ) * (7 / 3) ^ 8 < Real.exp 7 := by
    refine lt_of_lt_of_le ?_ hexp_sum
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_pos : 0 < Real.exp 7 := Real.exp_pos 7
  calc
    (3 : ℝ) ^ 9 / ((8 : ℕ).factorial : ℝ) * (7 / 3) ^ 8 * (Real.exp 7)⁻¹ <
        Real.exp 7 * (Real.exp 7)⁻¹ :=
      mul_lt_mul_of_pos_right hexp_gt (inv_pos.mpr hexp_pos)
    _ = 1 := mul_inv_cancel₀ hexp_pos.ne'

/-- Counterexample on `burstyCorpus`: the exact PLR test statistic
$\lambda_0 = -2(\ell_0(\hat{\theta}_0) - \ell_1(\hat{\boldsymbol{\alpha}}))$ strictly differs from
the unscaled-penalty expression `paperUnscaledPlrStat` (omitting the factor of `2` on
$\log f(\hat{\alpha}_{0,0}; \mu, \sigma^2)$). -/
theorem plrStat_ne_paperUnscaledPlrStat_burstyCorpus :
    plrStat burstyCorpus 0 3 (1 ^ 2) ≠ paperUnscaledPlrStat burstyCorpus 0 3 (1 ^ 2) := by
  have hc := burstyCorpus_counts
  have hsum : (docFreq burstyCorpus 0 : ℝ) + (compCollFreq burstyCorpus 0 : ℝ) ≠ 0 := by
    rw [hc.1, hc.2.2.2.1]
    norm_num
  have hrel := plrStat_eq_paperUnscaledPlrStat_add_log_penalty burstyCorpus 0 3 (1 ^ 2) hsum
  have hneg := log_gammaPenaltyPDF_burstyCorpus_neg
  linarith

/-- Asymptotic counterexample on `burstyCorpus` with $\mu = \bar{n} = 3$: as $\sigma \to 0^+$,
the difference between the defined PLR test statistic `plrStat` and the single-penalty expansion
`paperPlrExpansion` diverges to $+\infty$ (whereas `plrStat - plrStatExpansion` converges to `0`
by `tendsto_plrStat_sub_plrStatExpansion_zero`). -/
theorem tendsto_plrStat_sub_paperPlrExpansion_burstyCorpus_atTop :
    Tendsto
      (fun σ : ℝ ↦ plrStat burstyCorpus 0 3 (σ ^ 2) - paperPlrExpansion burstyCorpus 0 3 σ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have ha := burstyCorpus_assumptions
  exact tendsto_plrStat_sub_paperPlrExpansion_atTop burstyCorpus 0 ha.1 ha.2.2.2.2.2.1
    ha.2.2.1 ha.2.2.2.2.1

end IntendedDomainAndCounterexample

end Papers.arxiv_2604_00672
