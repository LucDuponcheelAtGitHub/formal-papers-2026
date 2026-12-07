# Mutual Information Second-Order Expansion Is Pearson's Chi-Square Statistic (`arXiv:2607.18425`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Marius Marinescu, *"Mutual Information second order expansion is the Pearson's chi-square statistic"* (`arXiv:2607.18425`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Marius Marinescu, *"Mutual Information second order expansion is the Pearson's chi-square statistic"* (`arXiv:2607.18425`, compiled source `main_arXiv_DnTn_Demo.tex`). Every main theorem statement and algebraic identity in the paper holds as stated; two minor precision notes encountered during formalization are documented below.

### 1. Variance Remainder Order in Theorem 1 (Section 2, line 188)

- **Source statement** (`main_arXiv_DnTn_Demo.tex`, Section 2, Theorem 1, line 188, prose following Eq. (2)):
  $$\mathbb{V}[B_n] = 2\,\mathrm{tr}(H\Sigma H\Sigma) + o(n^{-1}).$$
- **Formalization note**: For multinomial cell counts $N_n \sim \mathrm{Multinomial}(n, \bm{p})$ with $n \ge 1$ and $B_n = n(\hat{\bm{p}}_n - \bm{p})^\top H (\hat{\bm{p}}_n - \bm{p})$, expanding the fourth moment into the four nonzero index-pairing patterns of $n$ i.i.d. centered categorical draws yields the exact finite-sample identity
  $$\mathrm{Var}(B_n) = 2\,\mathrm{tr}(H\Sigma H\Sigma) + \frac{\mathrm{quadFormVarRem}(\bm{p})}{n}$$
  (`Papers.arxiv_2607_18425.variance_quadFormStat_eq`), where $\mathrm{quadFormVarRem}(\bm{p}) = \mu_4 - (\mathrm{tr}(H\Sigma))^2 - 2\,\mathrm{tr}(H\Sigma H\Sigma)$ is a distribution-dependent constant independent of $n$. In general $\mathrm{quadFormVarRem}(\bm{p}) \neq 0$, so the remainder is $\Theta(n^{-1}) = O(n^{-1})$ (`Papers.arxiv_2607_18425.isBigO_variance_quadFormStat_sub`) rather than $o(n^{-1})$ (which would require $n(\mathrm{Var}(B_n) - 2\,\mathrm{tr}(H\Sigma H\Sigma)) \to 0$).
- **Counterexample**: On the non-uniform $2 \times 2$ independent table $p_{00} = 1/6, p_{01} = 1/3, p_{10} = 1/6, p_{11} = 1/3$, `Papers.arxiv_2607_18425.exists_variance_remainder_nonzero_witness` proves $\mathrm{quadFormVarRem}(\bm{p}) \neq 0$, so $n(\mathrm{Var}(B_n) - 2\,\mathrm{tr}(H\Sigma H\Sigma)) = \mathrm{quadFormVarRem}(\bm{p}) \not\to 0$.

### 2. Intermediate Display Subscripts in Appendix A

- **Source lines** (`main_arXiv_DnTn_Demo.tex`, lines 513, 522, 567, 617, 620, 630, 654):
  - Line 513 writes $(p_{1*} - p^0_{11})/p_{*1}$ in place of $(p_{1*} - p^0_{11})/p_{1*}$, while line 514 simplifies to the exact value $-1$.
  - Line 522 writes $p^0_{IJ}/p_{^J}$ for $p^0_{IJ}/p_{*J}$, and line 567 writes $\sum_{k=1}^{I-1} p^0_{kJ} / p_{I*}$ for $\sum_{k=1}^{I-1} p^0_{kJ} / p_{*J}$; the subsequent simplified expressions in both lines are exact.
  - Lines 617 and 620 omit the leading minus sign on the right-hand sides for $-\hat{\bm{p}}_n^\top(C\hat{\bm{p}}_n^0)$ and $-(\hat{\bm{p}}_n^0)^\top(C\hat{\bm{p}}_n)$, which is restored when combining terms in lines 635–636.
  - Lines 630 and 654 label the combined $(B + C)$ quadratic form as $(A + B)$, before adding the $A$ quadratic form in line 663 to obtain the exact total $(A + B + C)$ identity in line 679.
- **Formalization note**: All four individual quadratic-form expansions (`inner_hessianA_eq`, `inner_hessianB_eq`, `inner_hessianC_eq`, `inner_hessianB_add_hessianC_eq`) and the final identity `quadForm_miHessian_indepTable_eq` are proved with their exact algebraic expressions.

## Source & Attribution

- **Title**: *Mutual Information second order expansion is the Pearson's chi-square statistic*
- **Author(s)**: Marius Marinescu
- **Copyright**: Copyright © 2026 Marius Marinescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.18425 (`arXiv:2607.18425v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All formalizable definitions, algebraic identities, spectral properties, and asymptotic theorems from the compiled source (`main_arXiv_DnTn_Demo.tex`) are formalized in `namespace Papers.arxiv_2607_18425` under standard Lean axioms:

- **Section 2 (Second-Order Expansion & Hessian Decomposition)**:
  - Contingency-table mutual information `tableMI` (Eq. (1)) and its equivalence `ofReal_tableMI_eq_mutualInfo` with `InformationTheory.mutualInfo` on discrete product measures.
  - Reduced $(IJ - 1)$-cell simplex coordinates (`ReducedCell`, `simplexExtend`, `tangentExtend`) and exact second partial derivatives `secondDeriv_reducedMI_update_eq_miHessian` recovering the Hessian decomposition $H = A + B + C$ (Eq. (3)).
  - Exact expectation `integral_quadFormStat_eq_trace` ($\mathbb{E}[B_n] = \mathrm{tr}(H\Sigma)$), exact finite-sample variance `variance_quadFormStat_eq` ($\mathrm{Var}(B_n) = 2\,\mathrm{tr}(H\Sigma H\Sigma) + \mathrm{quadFormVarRem}(\bm{p}) / n = 2\,\mathrm{tr}(H\Sigma H\Sigma) + O(n^{-1})$), second-order expansion in probability `tendsto_multinomialMeasure_abs_two_mul_tableMI_sub_quadFormStat_ge` ($2n\,\mathrm{MI}(\hat{\bm{p}}_n) - B_n \xrightarrow{\mathbb{P}} 0$), and weighted chi-square weak limits `tendstoInDistribution_quadFormStat_weightedChiSq` and `tendstoInDistribution_two_mul_tableMI_weightedChiSq` (Section 2, Theorem 1 and Eq. (2)).
- **Section 3 (Independence Hypothesis Testing & Connections with $G_n^2$ and $\chi_n^2$)**:
  - Spectral collapse under $H_0$: idempotency `(Σ H)^2 = Σ H` (`mul_miHessian_idempotent`), eigenvalues in $\{0, 1\}$ (`eigenvalues_sandwich_miHessian_eq_zero_or_one`), and trace $(I - 1)(J - 1)$ (`trace_miHessian_mul_covMatrix_eq`).
  - Null $\chi^2_{(I-1)(J-1)}$ limit `tendstoInDistribution_two_mul_tableMI_chiSquared` and asymptotic acceptance coverage `tendsto_measureReal_mem_miAcceptRegion` ($\mathbb{P}_{H_0}(R_0) \to 1 - \alpha$).
  - Exact likelihood-ratio identity `gSqStat_eq_two_mul_tableMI` ($G_n^2 = -2\ln\Lambda = 2n\,\mathrm{MI}(\hat{\bm{p}}_n) = T_n^1$, Eqs. (7)–(9)), plug-in equivalence `testStatTwoPlugIn_eq_pearsonChiSqStat` ($T_n^{2,\mathrm{plug}} = \chi_n^2$, Eq. (10)), exact higher-order decomposition `gSqStat_eq_pearsonChiSqStat_add_remainder` ($G_n^2 = \chi_n^2 + 2n\,R(\hat{\bm{p}}_n, \hat{\bm{p}}_n^*)$, Eq. (11)), and asymptotic equivalence `tendsto_multinomialMeasure_abs_pearsonChiSqStat_sub_quadFormStat_ge` ($\chi_n^2 - T_n^2 \xrightarrow{\mathbb{P}} 0$).
- **Appendix A**:
  - Individual quadratic-form expansions `inner_hessianA_eq`, `inner_hessianB_eq`, `inner_hessianC_eq`, and `inner_hessianB_add_hessianC_eq` combining into `quadForm_miHessian_indepTable_eq`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2607.18425.lean`](Papers/arxiv_2607_18425/) | Root re-export module |
| [`Papers/arxiv-2607.18425/Defs.lean`](Papers/arxiv_2607_18425/Defs.lean) | Contingency tables, marginals, `tableMI`, `ReducedCell`, Hessian $H = A + B + C$, $\Sigma$, and test statistics |
| [`Papers/arxiv-2607.18425/HessianCalculus.lean`](Papers/arxiv_2607_18425/HessianCalculus.lean) | Partial derivatives of `tableMI`, quadratic form & PSD of $H$, Appendix A expansions, $G_n^2 = T_n^1$, $T_n^{2,\mathrm{plug}} = \chi_n^2$, and Eq. (11) Taylor remainder |
| [`Papers/arxiv-2607.18425/SpectralStructure.lean`](Papers/arxiv_2607_18425/SpectralStructure.lean) | Multinomial covariance identification, idempotency and trace $(I - 1)(J - 1)$ of $H\Sigma$ under $H_0$, exact mean and $O(n^{-1})$ variance of $B_n$ |
| [`Papers/arxiv-2607.18425/Asymptotics.lean`](Papers/arxiv_2607_18425/Asymptotics.lean) | Multinomial CLT, Theorem 1 second-order stochastic expansion and weighted $\chi^2$ limit, Section 3 null $\chi^2_{(I-1)(J-1)}$ limits and plug-in equivalence, and concrete witnesses |
| `## Formalization Notes` | Formalization notes and finite-sample variance remainder precision |
