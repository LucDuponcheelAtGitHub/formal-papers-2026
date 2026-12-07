# Common TF–IDF Variants in a Penalized Likelihood-Ratio Test for Word Burstiness

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of `arXiv:2604.00672v2`.

## Formalization Notes

The following discrepancies in `arXiv:2604.00672v2` were noted and resolved during Lean 4 formalization.

### 1. Transposed Base and Exponent in the Prose Step of Claim 1 (`arXiv:2604.00672v2`, Section 4.1)

- **Source location**: `arXiv:2604.00672v2`, Section 4.1 (derivation of Claim 1).
- **Note**: In the prose paragraph preceding Eq. (4.3), the large-parameter quotients $\Gamma(n_{\neg ij} + \alpha_{\neg i}) / \Gamma(\alpha_{\neg i})$ and $\Gamma(n_j + \alpha_{0i}) / \Gamma(\alpha_{0i})$ are written as $n_{\neg ij}^{\alpha_{\neg i}} + \mathcal{O}(1 / \alpha_{\neg i})$ and $n_j^{\alpha_{0i}} + \mathcal{O}(1 / \alpha_{0i})$, transposing the base and exponent relative to DLMF (5.11.12). In the immediately following displayed equation Eq. (4.3) and in Claim 1 itself (Eq. (4.1)), the authors use the true asymptotics $\alpha_{\neg i}^{n_{\neg ij}}(1 + \mathcal{O}(\alpha_{\neg i}^{-1}))$ and $\alpha_{0i}^{n_j}(1 + \mathcal{O}(\alpha_{0i}^{-1}))$.
- **Counterexample and amended statement**: In `Papers/arxiv_2604_00672/BetaBinomialApprox.lean`, theorem `Papers.arxiv_2604_00672.not_isBigO_gamma_quotient_swapped_pow` (instantiated on `burstyCorpus` in `Papers.arxiv_2604_00672.not_isBigO_burstyCorpus_swapped_pow`) proves that for every integer $r \ge 1$, $\Gamma(r + z) / \Gamma(z) - r^z$ is not $\mathcal{O}(1 / z)$ as $z \to \infty$. Theorem `Papers.arxiv_2604_00672.isBigO_gamma_add_nat_div_pow_sub_one` proves the intended DLMF (5.11.12) expansion $(\Gamma(r + z) / \Gamma(z)) / z^r - 1 = \mathcal{O}(1 / z)$, and theorems `betaBinomialPMF_doc_div_approx_tendsto_one` and `prod_betaBinomialPMF_div_approx_tendsto_one` establish Claim 1.

### 2. Unnegated Sign in Prose Positivity Condition for $\hat{\alpha}_{0i}$ (`arXiv:2604.00672v2`, Section 4.4)

- **Source location**: `arXiv:2604.00672v2`, Section 4.4 (concluding paragraph after Eq. (4.12)).
- **Note**: Rearranging $\hat{\alpha}_{0i} = \frac{\sigma^2}{\mu}(b_i - n_i - 1 + \mu^2 / \sigma^2) > 0$, the prose writes that positivity requires $\mu^2 / \sigma^2 > b_i - n_i - 1$ rather than $\mu^2 / \sigma^2 > -(b_i - n_i - 1) = n_i - b_i + 1 = r_i$ (which the authors subsequently state properly in Claim 3 and Section 5.2). Because $b_i \le n_i$, $b_i - n_i - 1 \le -1 < 0$, so $\mu^2 / \sigma^2 > b_i - n_i - 1$ holds for every $\mu, \sigma > 0$ even when $\hat{\alpha}_{0i} \le 0$.
- **Counterexample and amended statement**: In `Papers/arxiv_2604_00672/TermWeighting.lean`, theorem `Papers.arxiv_2604_00672.penalizedPrecisionMLE_burstyCorpus_neg_despite_unnegated_bound` shows on `burstyCorpus` with $\mu = \bar{n} = 3 > 0$ and $\sigma^2 = 9 > 0$ that $\mu^2 / \sigma^2 = 1 > -2 = b_0 - n_0 - 1$ holds while $\hat{\alpha}_{0,0} = -3 < 0$. In `Papers/arxiv_2604_00672/PenalizedMLE.lean`, theorem `Papers.arxiv_2604_00672.penalizedPrecisionMLE_pos_iff` proves the exact characterization $\hat{\alpha}_{0i} > 0 \iff r_i < \mu^2 / \sigma^2$.

### 3. Omitted Factor of `2` on the Log-Penalty Term in Claim 3 (`arXiv:2604.00672v2`, Section 5.2)

- **Source location**: `arXiv:2604.00672v2`, Section 5.2 (Claim 3, and Eqs. (5.2), (5.8), (5.9)).
- **Note**: Section 5.1 (Eq. (5.1)) defines the penalized likelihood-ratio statistic as $\lambda_i \stackrel{\text{def}}{=} -2(\ell_0(\hat{\theta}) - \ell_1(\hat{\boldsymbol{\alpha}}))$, where the penalized log-likelihood $\ell_1(\boldsymbol{\alpha}) = \sum_{j=1}^d \ell(\boldsymbol{\alpha} \mid d_j) + \log f(\alpha_{0i}; \mu, \sigma^2)$ is defined in Section 4.4 (Eq. (4.9)). In the first step of the derivation in Section 5.2, the outer factor of $-2$ is distributed across $\sum_{j=1}^d \ell(\hat{\boldsymbol{\alpha}} \mid d_j)$ but omitted from $-\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$, resulting in $+\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$ rather than $+2\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$ in Eqs. (5.8)–(5.9) and in the Stirling-approximated expansion Eq. (5.2) of Claim 3. In addition, Claim 3 implicitly uses the Section 5 standing choice $\mu = n / d$ (noted explicitly by the authors in prose at the end of Section 5.2).
- **Counterexample and amended statement**:
  - In `Papers/arxiv_2604_00672/TermWeighting.lean`, `Papers.arxiv_2604_00672.burstyCorpus` defines a 2-term, 4-document collection satisfying all standing and local assumptions of the model (`burstyCorpus_assumptions`: $d = 4 > 0$, $b_{\neg 0} = d$, $0 < b_0 < n_0$, $0 < n_{\neg 0}$, $\mu = n / d = 3$, $\sigma = 1$, and $\eta^2 - r_0 = 7 \ge 1$). Theorem `Papers.arxiv_2604_00672.plrStat_ne_paperUnscaledPlrStat_burstyCorpus` proves that `plrStat` strictly differs from the single-penalty expression `paperUnscaledPlrStat` of Eq. (5.8) at $(\mu, \sigma) = (3, 1)$, and theorem `Papers.arxiv_2604_00672.tendsto_plrStat_sub_paperPlrExpansion_burstyCorpus_atTop` proves that `plrStat - paperPlrExpansion` diverges to $+\infty$ in the Stirling regime $\sigma \to 0^+$.
  - In `Papers/arxiv_2604_00672/LikelihoodRatioTest.lean`, theorems `plrStat_eq_exact`, `plrStat_eq_pre_mu`, `abs_plrStat_sub_plrStatExpansion_le`, and `tendsto_plrStat_sub_plrStatExpansion_zero` establish the exact identities (with $+2\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$) and sharp repaired TF–ICF / BTF–IDF expansion `plrStatExpansion` (with explicit Stirling error bound $4 / \eta^2 \to 0$ under $\mu = n / d$ and $\eta^2 > r_i$). Because Section 6.2 defines the document-level score $\lambda_{ij}$ from the single-penalty expansion, `paperUnscaledPlrStat`, `paperPlrExpansion`, and `abs_paperUnscaledPlrStat_sub_paperPlrExpansion_le` (with error bound $2 / \eta^2$) are also formalized alongside `two_mul_sum_docPlrComponent_sub_eq_paperPlrExpansion` and `two_mul_sum_repairedDocPlrComponent_sub_eq_plrStatExpansion`.

## Source & Attribution

- **Title**: *Common TF–IDF variants arise as key components in the test statistic of a penalized likelihood-ratio test for word burstiness*
- **Author(s)**: Zeyad Ahmed, Paul Sheridan, Michael McIsaac, Aitazaz A. Farooque
- **Copyright**: Copyright © 2026 Zeyad Ahmed, Paul Sheridan, Michael McIsaac, Aitazaz A. Farooque (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00672 (`arXiv:2604.00672v2`); arXiv cs.CL (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All mathematical definitions, claims, derivations, and analytical remarks in Sections 2, 4, 5, Section 6.2 (the document-level score $\lambda_{ij}$ and sigmoid term-weighting scheme $\mathcal{S}(\lambda_{ij})$), and Appendices A.1–A.3 of `arXiv:2604.00672v2`.
- **Out-of-scope empirical content**: Simulated contour/scatterplot illustrations and Naive Bayes text-classification experiments on the *20 Newsgroups* and *R8* datasets (Sections 4.5, 6.1–6.3, and the numerical sensitivity grids in Appendix A.3).

## Section-to-Module Mapping

| Source section (`arXiv:2604.00672v2`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 2.1–2.2 (Table 1, Eqs. (2.1)–(2.3)) | `Papers/arxiv_2604_00672/BagOfWords.lean` | Bag-of-words collection summary statistics ($b_{ij}, b_i, n_i, n_j, n, n_{\neg ij}, n_{\neg i}, b_{\neg i}, r_i, \bar{n}$), collapsed target-complement collection $\mathcal{C}_i$, TF–IDF, BTF–IDF, and TF–ICF weights, nonnegativity, dominance `btfidf ≤ tfidf`, and collection-sum identities. |
| Section 2.3–2.4 (Eqs. (2.4)–(2.8)) | `Papers/arxiv_2604_00672/LanguageModels.lean` | Dirichlet-multinomial and beta-binomial PMFs on `TauCeti.Probability.dirichletMultinomialMeasure` and `TauCeti.Probability.betaBinomialMeasure`, compound mixture integrals, Gamma/Beta PMF formulas, marginalization to target-complement counts, prior expectations, and convergence to multinomial/binomial laws as precision $\to \infty$. |
| Section 4.1 (Claim 1, Eqs. (4.1)–(4.3)), Appendix A.1 | `Papers/arxiv_2604_00672/BetaBinomialApprox.lean` | Digamma logarithmic derivative and Taylor remainders $\Gamma(x+a) = \Gamma(x) + O(a)$, Laurent constant term at $0^+$, large-parameter Gamma-quotient expansion, and document/collection ratio limit `1` for Claim 1. |
| Section 4.2–4.5 (Eqs. (4.4)–(4.6), (4.8)–(4.9)) | `Papers/arxiv_2604_00672/PenalizedObjective.lean` | Gamma precision penalty on `ProbabilityTheory.gammaMeasure` and `gammaPDFReal` (mean $\mu$, variance $\sigma^2$), exact and approximate penalized likelihoods and log-likelihoods, and unpenalized precision ridge non-identifiability. |
| Section 4.4 (Claim 2, Eqs. (4.7), (4.11)–(4.12)) | `Papers/arxiv_2604_00672/PenalizedMLE.lean` | Partial derivatives (`HasDerivAt`) of the penalized collection log-likelihood, closed-form penalized MLEs $(\hat{\alpha}_i, \hat{\alpha}_{\neg i}, \hat{\alpha}_{0i})$, and global strict optimality and uniqueness on $(0, \infty)^2$. |
| Section 5.1, Section 5.2 (factorial remark), Appendix A.2 | `Papers/arxiv_2604_00672/StirlingPenalty.lean` | Real Stirling error bound $|\log \Gamma(z) - ((z - \tfrac{1}{2})\log z - z + \log\sqrt{2\pi})| \le 2/z$, asymptotic growth $\log((k - 1)!) = k \log k - k + O(\log k)$, exact and Stirling-approximated $\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$, and binomial null MLE optimality. |
| Section 5.1–5.2 (Claim 3, Eqs. (5.1)–(5.2), (5.8)–(5.9)) | `Papers/arxiv_2604_00672/LikelihoodRatioTest.lean` | Penalized likelihood-ratio statistic $\lambda_i$, pre-Stirling and pre-$\mu$ identities, and exact and Stirling-approximated TF–ICF / BTF–IDF expansions (with convergence of the repaired expansion and divergence of the unscaled-penalty expression as $\sigma \to 0^+$). |
| Section 6.2 (document-level score $\lambda_{ij}$), Appendix A.3 | `Papers/arxiv_2604_00672/TermWeighting.lean` | Document-level burstiness component $\lambda_{ij}$ with $\max(1, \eta^2 - r_i)$ clamping, additive collection identity $2 \sum_{j=1}^d \lambda_{ij} - \log\sqrt{2\pi}$, sigmoid term-weighting scheme $\mathcal{S}(\lambda_{ij}) \in (0, 1)$ via `Real.sigmoid`, and concrete verification on `burstyCorpus`. |

## Statement & Derivation Notes

Three minor algebraic discrepancies identified while formalizing `arXiv:2604.00672v2` — a base/exponent swap in a prose intermediate step in Section 4.1, an unnegated sign when rearranging $\hat{\alpha}_{0i} > 0$ in prose in Section 4.4, and an omitted factor of `2` on $\log f(\hat{\alpha}_{0i}; \mu, \sigma^2)$ when expanding $\lambda_i = -2(\ell_0(\hat{\theta}) - \ell_1(\hat{\boldsymbol{\alpha}}))$ in Section 5.2 — are documented with compiling counterexamples and amended statements in `## Formalization Notes`.
