# Bounds on Intrinsic Bayes Factors and Least Favorable Intrinsic Priors for General Statistical Hypothesis Testing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified mathematical discrepancies found in the compiled text of
`sn-article.tex` (`arXiv:2607.10035`, `2026-07-10`) during Lean 4
formalization. Uncompiled `\begin{comment}...\end{comment}` blocks are excluded. All formulas
below are checked under the paper's own standing assumptions and definitions.

### 1. Profile Likelihood Ratio Exponent and Normalization (`sn-article.tex`, Section 2.1.1, line 420)

- **Compiled statement**: In the normal precision testing problem ($y_i \stackrel{\text{i.i.d.}}{\sim}
  \mathcal{N}(\mu, h^{-1})$, $H_0 : h = h_0$ vs $H_1 : h \neq h_0$), line 420 displays
  $$LR_{01} = (S_n^2 h_0)^{n/2} \exp\!\left(-\frac{n}{2}(h_0 S_n^2 - 1)\right).$$
- **Note**: Maximizing the joint Gaussian likelihood $L(\mu, h; \mathbf{y}) =
  (2\pi)^{-n/2} h^{n/2} \exp(-\frac{h}{2}\sum_{i=1}^n (y_i - \mu)^2)$ over $\mu$ at $h = h_0$ gives
  $(2\pi)^{-n/2} h_0^{n/2} \exp(-h_0 S_n^2 / 2)$, while maximizing over both $\mu$ and $h > 0$
  attains its maximum at $(\hat{\mu}, \hat{h}) = (\bar{y}, n / S_n^2)$, yielding
  $(2\pi)^{-n/2} (n / S_n^2)^{n/2} \exp(-n/2)$. Taking the ratio gives
  $$LR_{01}(\mathbf{y}) = \left(\frac{h_0 S_n^2}{n}\right)^{n/2} \exp\!\left(-\frac{1}{2}(h_0 S_n^2 - n)\right)$$
  rather than $(S_n^2 h_0)^{n/2} \exp(-\frac{n}{2}(h_0 S_n^2 - 1))$.
- **Lean verification and repair (`Papers/arxiv_2607_10035/NormalPrecision.lean`)**:
  - Repaired closed form: `normalPrecLR01_eq` (with maxima `sSup_normalPrecLik_null_eq`,
    `sSup_normalPrecLik_full_eq`).
  - General discrepancy theorem and concrete witness: `normalPrecLR01_discrepancy_of_mul_eq_nat`
    and `normalPrecLR01_counterexample_fin_two` ($n = 2$, $h_0 = 1$, $\mathbf{y} = (1, -1)$:
    $h_0 S_2^2 = 2$, so $LR_{01}(\mathbf{y}) = 1$, whereas $(S_2^2 h_0)^{2/2}
    \exp(-\frac{2}{2}(h_0 S_2^2 - 1)) = 2 e^{-1} \neq 1$).

### 2. Scale Parameter of the Least Favorable Cauchy Prior on $\mu$ (`sn-article.tex`, Section 3.2, lines 871–872)

- **Compiled statement**: Integrating $h > 0$ out of the joint least favorable prior
  $\pi^{\mathrm{LF}}(\mu, h \mid \hat{d} = \sqrt{2/h_0})$ yields a Cauchy distribution
  $\mathrm{Cauchy}(\bar{y}(\ell), \gamma)$, which lines 871–872 write as proportional to
  $((2h_0)^{-1} + (\mu - \bar{y}(\ell))^2)^{-1}$ with normalizing constant $4h_0\pi$ / $8\pi$ and
  scale parameter $\gamma = \sqrt{2h_0}$.
- **Note**: Integrating the normalized joint prior
  $\pi^{\mathrm{LF}}(\mu, h) = \frac{\sqrt{2/h_0}}{2\pi} \exp(-\frac{h}{2}[1/h_0 + 2(\mu - \bar{y}(\ell))^2])$
  over $h \in (0, \infty)$ yields
  $$\pi^{\mathrm{LF}}(\mu) = \frac{\sqrt{2/h_0}}{2\pi \left(\frac{1}{2h_0} + (\mu - \bar{y}(\ell))^2\right)}
  = \frac{1}{\pi \gamma \left(1 + \left(\frac{\mu - \bar{y}(\ell)}{\gamma}\right)^2\right)},
  \qquad \gamma = \frac{1}{\sqrt{2h_0}}.$$
  Because $\gamma^2 = \frac{1}{2h_0}$, the Cauchy scale is $\gamma = 1/\sqrt{2h_0}$ rather than
  $\sqrt{2h_0}$ (and the density integrates to $1$ without the extra $8\pi$ / $4h_0\pi$ factors).
- **Lean verification and repair (`Papers/arxiv_2607_10035/NormalPrecision.lean`)**:
  - Repaired closed form and Cauchy identification: `normalPrecPriorLFMu_eq` and
    `normalPrecPriorLFMu_eq_cauchyPDFReal`.
  - Counterexample: `normalPrecCauchyScale_ne_sqrt` and `not_exists_const_mul_cauchyPDFReal_sqrt`
    (at $h_0 = 1$ and $\bar{y}_s = 0$, $\pi^{\mathrm{LF}}(\mu)$ is not proportional to a Cauchy
    density with scale $\sqrt{2}$ for any constant $c \in \mathbb{R}$).

### 3. Radical Scope in Minimal Training Marginal $m_1^N$ (`sn-article.tex`, Section 2.3, line 499)

- **Compiled statement**: Under $M_1 : Y_i \sim \mathcal{N}(\mu, \sigma_1^2)$ with modified
  Jeffreys prior $\pi_1^N(\mu, \sigma_1) = \sigma_1^{-2}$ (`sn-article.tex:497`), line 499 writes
  $$m_1^N(y^*(\ell)) = \frac{1}{\sqrt{\pi(y_1^* - y_2^*)^2}}.$$
- **Note**: Evaluating the two-dimensional integral
  $\int_0^\infty \int_{-\infty}^\infty (2\pi)^{-1} \sigma^{-2} \exp(-[(y_1^* - \mu)^2 +
  (y_2^* - \mu)^2]/(2\sigma^2)) \sigma^{-2}\, d\mu\, d\sigma$ produces
  $$m_1^N(y^*(\ell)) = \frac{1}{\sqrt{\pi}\,(y_1^* - y_2^*)^2},$$
  with $(y_1^* - y_2^*)^2$ outside the square root (which agrees with line 508, where
  $B_{01} = m_0^N / m_1^N = \frac{(y_1^* - y_2^*)^2}{2\sqrt{\pi}((y_1^*)^2 + (y_2^*)^2)}$).
  (Line 1083 also has a small notation typo $y_1 - y_2$ in the intermediate fraction before writing
  $D^2$ on line 1084.)
- **Lean verification and repair (`Papers/arxiv_2607_10035/NormalMeanUnknownVar.lean`)**:
  - Amended formula: `unknownVarM1N_fin_two`.
  - Counterexample: `unknownVarM1N_fin_two_ne_printed_sqrt` and
    `unknownVarM1N_fin_two_counterexample` (at $(y_1^*, y_2^*) = (2, 0)$,
    $m_1^N(2, 0) = (4\sqrt{\pi})^{-1} \neq (2\sqrt{\pi})^{-1}$).

### 4. Modified-Jeffreys LF Prior $\pi_1^{\mathrm{LF}}$ and $D$-Dependence of $B_{10}^{\mathrm{LF}}$ (`sn-article.tex`, Section 3.4, lines 1108, 1123–1125, 1131)

- **Compiled statement**: Continuing the unknown-variance normal mean test under
  $\pi_0^N(\sigma) = \sigma^{-1}$ and $\pi_1^N(\mu, \sigma) = \sigma^{-2}$ (`sn-article.tex:497`)
  with centered extreme training sample $y^* = (\mu_0 + D/2, \mu_0 - D/2)$ ($D \neq 0$), line 1108
  prints $\pi_1^{\mathrm{LF}}(\mu, \sigma) = \frac{|D|}{\pi} \sigma^{-3}
  \exp(-D^2/(4\sigma^2) - (\mu - \mu_0)^2/\sigma^2)$, lines 1123–1125 compute $m_1^{\mathrm{LF}}(y)$
  with prefactor $|D|/\sqrt{\pi}$, $\Gamma((n+1)/2)$, and exponent $-(n+1)/2$, and line 1131 states
  $$B_{10}^{\mathrm{LF}}(y) = \frac{m_1^{\mathrm{LF}}(y)}{m_0^{\mathrm{LF}}(y)} =
  \sqrt{\frac{2}{n}} \left(\frac{S_0^2}{S_1^2}\right)^{n/2}.$$
- **Note**:
  1. Under $\pi_1^N(\mu, \sigma) = \sigma^{-2}$ and $m_1^N(y^*) = (\sqrt{\pi} D^2)^{-1}$, the
     normalized posterior LF prior is
     $$\pi_1^{\mathrm{LF}}(\mu, \sigma) = \frac{D^2}{2\sqrt{\pi}}\,\sigma^{-4}
     \exp\!\left(-\frac{D^2}{4\sigma^2} - \frac{(\mu - \mu_0)^2}{\sigma^2}\right),$$
     whereas $\frac{|D|}{\pi} \sigma^{-3} \exp(\dots)$ corresponds to $\pi_1^N(\mu, \sigma) = \sigma^{-1}$.
  2. Integrating against the true $\sigma^{-4}$ prior yields
     $$m_1^{\mathrm{LF}}(y) = \frac{D^2}{4}\sqrt{\frac{2}{n+2}}\,(2\pi)^{-n/2}
     \Gamma\!\left(\frac{n+2}{2}\right)\left(\frac{1}{2}\!\left(S_1^2 + \frac{2n}{n+2}(\bar{y} - \mu_0)^2\right) + \frac{D^2}{4}\right)^{-(n+2)/2},$$
     so the true ratio is the expanded-sample Bayes factor
     $$B_{10}^{\mathrm{LF}}(y; D) = \sqrt{\frac{2}{n+2}}
     \left(\frac{\frac{S_0^2}{2} + \frac{D^2}{4}}{\frac{1}{2}\!\left(S_1^2 + \frac{2n}{n+2}(\bar{y} - \mu_0)^2\right) + \frac{D^2}{4}}\right)^{(n+2)/2} = B_{10}^N(y, y^*) B_{01}^N(y^*).$$
     Under both the $\sigma^{-4}$ prior and the printed lines 1120–1125 ratio, the $D$-terms do not
     cancel and the ratio differs from $\sqrt{2/n}(S_0^2/S_1^2)^{n/2}$ (which instead equals
     $UB_T(y) = LB_T(y)^{-1}$ from line 533; Sections 3.4.1 and 3.5 subsequently compare
     $B_{01}^{\mathrm{IP}}$ and $B_{01}^{\mathrm{BIC}}$ against that $LB_T(y)$ formula).
- **Lean verification and repair (`Papers/arxiv_2607_10035/NormalMeanUnknownVar.lean`)**:
  - Repaired prior, marginal, ratio, and expanded-sample identity: `unknownVarPrior1LF_eq_posterior`,
    `unknownVarM1LF_eq`, `unknownVarB10LF_eq`, `unknownVarB10LF_eq_expanded`.
  - Counterexamples: `unknownVarPrior1LF_ne_printed` (for all $\mu_0, \mu$ and $D \neq 0$) and
    `unknownVarB10LF_erratum_witness` ($n = 2$, $\mu_0 = 0$, $y = (1, 3)$, $D \in \{1, 2\}$, ruling
    out both $D$-independence and equality with $\sqrt{2/n}(S_0^2/S_1^2)^{n/2}$ under both the
    true and printed formulas).

### 5. General Prior Prefactors and Gamma Ratio in Nested Linear Models (`sn-article.tex`, Section 2.4.1, lines 689–692, 698; ANOVA index typo line 752)

- **Compiled statement**: For nested normal-linear models $M_i : \mathbf{y} = \mathbf{A}_i \theta_i + \epsilon_i$
  under generalized priors $\pi(\theta_i, \sigma) \propto c_i \sigma^{-(1 + q_i)}$, lines 689 and 692
  state
  $$m_i(\mathbf{y}) \propto c_i \sqrt{|\mathbf{A}_i^T \mathbf{A}_i|^{-1} [4\pi]^{p_i} \mathbf{R}_i(\mathbf{y})^{-(n + q_i - p_i)}}, \qquad
  B_{01}^N(\mathbf{y}) = \frac{c_0}{c_1} \sqrt{[4\pi]^{p_0 - p_1} \frac{|\mathbf{A}_1^T \mathbf{A}_1|}{|\mathbf{A}_0^T \mathbf{A}_0|} \frac{[\mathbf{R}_1(\mathbf{y})]^{n + q_1 - p_1}}{[\mathbf{R}_0(\mathbf{y})]^{n + q_0 - p_0}}},$$
  and line 698 prints exponent $n + q_0 + p_0$ on $\mathbf{R}_0(\mathbf{y})$ (and line 703 prints $q$
  for $q_0$). Line 752 also prints $\prod_{i=1}^n n_i$ in place of $\prod_{i=1}^m n_i$.
- **Note**: Integrating out $\theta_i \in \mathbb{R}^{p_i}$ and $\sigma \in (0, \infty)$ gives
  $$m_i(\mathbf{y}) = \frac{c_i}{2}\,\pi^{-(n - p_i)/2}\,2^{q_i/2}\,
  \Gamma\!\left(\frac{n + q_i - p_i}{2}\right) |\mathbf{A}_i^T \mathbf{A}_i|^{-1/2}
  \mathbf{R}_i(\mathbf{y})^{-(n + q_i - p_i)/2},$$
  so the general Bayes factor is
  $$B_{01}^N(\mathbf{y}) = \frac{c_0}{c_1}\,\pi^{(p_0 - p_1)/2}\,2^{(q_0 - q_1)/2}\,
  \frac{\Gamma\!\left(\frac{n + q_0 - p_0}{2}\right)}{\Gamma\!\left(\frac{n + q_1 - p_1}{2}\right)}
  \sqrt{\frac{|\mathbf{A}_1^T \mathbf{A}_1|}{|\mathbf{A}_0^T \mathbf{A}_0|}}\,
  \frac{\mathbf{R}_1(\mathbf{y})^{(n + q_1 - p_1)/2}}{\mathbf{R}_0(\mathbf{y})^{(n + q_0 - p_0)/2}}.$$
  When $q_0 - p_0 = q_1 - p_1$ (such as the Full Jeffreys prior $q_i = p_i$ and Modified Jeffreys
  prior $q_0 = 0, q_1 = p_1 - p_0$), the Gamma ratio equals $1$ and the prefactor simplifies to
  $(2\pi)^{(p_0 - p_1)/2}$ (which still cancels completely in $B_{10}^N(\mathbf{y}) B_{01}^N(\mathbf{y}(\ell))$);
  for general $(q_0, q_1)$ such as the Reference prior $q_0 = q_1 = 0$, the Gamma ratio is
  non-trivial and $2^{(q_0 - q_1)/2} = 1$.
- **Lean verification and repair (`Papers/arxiv_2607_10035/LinearModelANOVA.lean`)**:
  - Repaired general marginal and Bayes factor: `linearModelMarginal_eq`, `linearModelB01N_eq`,
    `linearModelB01N_eq_of_sub_eq`, and `det_anovaDesign1_div_det_anovaDesign0`.
  - Counterexample: `gamma_one_div_gamma_one_half_ne_one` and
    `linearModelB01N_refPrior_fin_three_counterexample` ($n = 3$, $p_0 = 1$, $p_1 = 2$,
    $q_0 = q_1 = 0$, $c_0 = c_1 = 1$, where $B_{01}^N = 1/(\pi\sqrt{3})$ rather than the
    displayed $[4\pi]$ formula).

## Source & Attribution

- **Title**: *Bounds on Intrinsic Bayes Factors and Least Favorable Intrinsic Priors for General Statistical Hypothesis Testing*
- **Author(s)**: Fernando E. Betancourt, Richard Clare, Luis R. Pericchi
- **Copyright**: Copyright © 2026 Fernando E. Betancourt, Richard Clare, Luis R. Pericchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10035 (`arXiv:2607.10035v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all compiled mathematical sections, definitions, propositions, examples,
data applications, and asymptotic limits of
`sn-article.tex` (`arXiv:2607.10035`, `2026-07-10`) **in Lean with
standard axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra
axioms or open conjectures.

Uncompiled `\begin{comment}...\end{comment}` blocks (such as the commented exponential example) and
external plotting image assets referenced in `\includegraphics` (which are absent from the source
archive) are excluded. Five mathematical statement discrepancies found in the compiled text are
documented, witnessed by Lean counterexamples, and repaired in `## Formalization Notes`.

---

## Module Map and Main Results

| Source Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Sec. 1, Sec. 3.1, Sec. 4 | [`Framework.lean`](Papers/arxiv_2607_10035/Framework.lean) | Measure-theoretic `BayesianModel` with improper reference measures, `bayesFactor_cond_eq_mul` (Basic Lemma 1), `arithmeticIBF`/`geometricIBF`/`harmonicIBF`/`expectedIBF`/`medianIBF` upper/lower bounds (`ordering_upperBounds`, `ordering_lowerBounds`), `lfPrior` normalization, `lfBayesFactor_eq_expanded`, and improper-prior Gaussian separation witnesses |
| Sec. 2.1, Sec. 3.2 | [`NormalPrecision.lean`](Papers/arxiv_2607_10035/NormalPrecision.lean) | Exact Gamma–Gaussian marginals (`normalPrecMarginal0_eq`, `normalPrecMarginal1_eq`), cancellation of improper constants (`normalPrecB10_mul_normalPrecB01_fin_two_indep`), $LB_T(y)$ optimization (`normalPrecLBT_eq`), repaired profile likelihood ratio `normalPrecLR01_eq`, Gamma/Cauchy/Normal LF priors, Scale-Beta2 intrinsic prior, centered `normalPrecB01LFCentered_eq`, translation invariance, and $LB_T / B_{01}^{\mathrm{LF}} \to 1$ (`tendsto_normalPrecLBT_div_normalPrecB01LFCentered`) |
| Sec. 2.2, Sec. 3.3, Sec. 4.1 | [`NormalMeanKnownVar.lean`](Papers/arxiv_2607_10035/NormalMeanKnownVar.lean) | Exact marginals (`normalMeanKnownVarSingleM1N_eq_one`, `normalMeanKnownVarM1N_eq`), training-sample supremum (`iSup_normalMeanKnownVarSingleB01N`), $UB_T$ and $LB_T$, Gaussian LF prior (`normalMeanKnownVarLFPrior_eq_gaussianPDFReal`), $B_{01}^{\mathrm{LF}}(z)$ (`normalMeanKnownVarB10LF_eq`), $\lim_{n\to\infty} B_{01}^{\mathrm{IP}} / B_{01}^{\mathrm{LF}} = \sqrt{2}$ (`tendsto_normalMeanKnownVarB01IP_div_B01LF`), and expanded-sample verification (`normalMeanKnownVarB10N_expandedSample_mul_singleB01N`) |
| Sec. 2.3, Sec. 3.4, Sec. 3.5 | [`NormalMeanUnknownVar.lean`](Papers/arxiv_2607_10035/NormalMeanUnknownVar.lean) | Modified Jeffreys marginals (`unknownVarM0N_eq`, `unknownVarM1N_eq`), minimal-sample supremum $1/\sqrt{\pi}$ (`iSup_unknownVarB01N_fin_two`), $UB_T$ and $LB_T$, Inverse-Gamma and joint $\sigma^{-4}$ LF priors, expanded-sample identity (`unknownVarB10LF_eq_expanded`), strict $B_{01}^{\mathrm{IP}} \ge 2 B_{01}^{\mathrm{LF}}$ and $x \to 0^+$ limit (`two_mul_unknownVarB01LF_le_unknownVarB01IP`, `tendsto_unknownVarB01IP_div_unknownVarB01LF`), BIC $\sqrt{2}$ factor (`unknownVarB01BIC_eq_sqrt_two_mul_LBT`), and Gosset sleep-data bounds (`gossetSleep_B01LF_ss_bounds`, `gossetSleep_B01IP_bounds`) |
| Sec. 2.4.1–2.4.5, Sec. 3.6 | [`LinearModelANOVA.lean`](Papers/arxiv_2607_10035/LinearModelANOVA.lean) | Nested normal-linear model marginals (`linearModelMarginal_eq`), general vs Spiegelhalter–Smith Bayes factors (`linearModelB01N_eq`, `linearModelB01N_spiegelhalterSmith_eq`), dimensional replication determinant identity (`linearModel_det_sqrt_replication`), ANOVA designs & determinants (`det_gramMatrix_anovaDesign0`, `det_gramMatrix_anovaDesign1`), Full/Modified Jeffreys $UB_T$ (`anovaUBT_fullJeffreys_eq`, `anovaUBT_modifiedJeffreys_eq`), Reference prior unboundedness (`anovaRefPrior_bound_unbounded`), and Normal-Inverse-Gamma ANOVA LF priors (`anovaPriorLF0_cond_factorization`, `anovaPriorLF1_cond_factorization`) |
| Umbrella | [`../arxiv_2607_10035.lean`](Papers/arxiv_2607_10035/) | Re-exports all five formalization modules |

---
