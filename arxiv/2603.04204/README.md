# Beyond Mixtures and Products for Ensemble Aggregation: A Likelihood Perspective on Generalized Means

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Beyond Mixtures and Products for Ensemble Aggregation: A Likelihood
Perspective on Generalized Means* (`arXiv:2603.04204v1`).

## Source & Attribution

- **Title**: *Beyond Mixtures and Products for Ensemble Aggregation: A Likelihood Perspective on Generalized Means*
- **Author(s)**: Raphaël Razafindralambo, Rémy Sun, Frédéric Precioso, Damien Garreau, Pierre-Alexandre Mattei
- **Copyright**: Copyright © 2026 Raphaël Razafindralambo, Rémy Sun, Frédéric Precioso, Damien Garreau, Pierre-Alexandre Mattei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.04204 (`arXiv:2603.04204v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies density aggregation via normalized generalized power means of order
$r \in \overline{\mathbb{R}} = \mathbb{R} \cup \{-\infty, +\infty\}$, interpolating between
minimum pooling ($r = -\infty$), geometric / Product-of-Experts pooling ($r = 0$), linear / mixture
pooling ($r = 1$), and maximum pooling ($r = +\infty$). Its main theoretical results show that:

1. For any $k \ge 1$ probability densities on a measurable space $(\mathcal{X}, \mu)$ and any
   $r \in \overline{\mathbb{R}}$, the normalizing constant satisfies $Z_{k,r} = \int M_{k,r}\,\mathrm{d}\mu \le k < \infty$,
   and for $r \le 1$ satisfies $Z_{k,r} \le 1$ (so $-\log Z_{k,r} \ge 0$).
2. Whenever $r \in [0, 1]$, the normalized generalized power mean density $\mathring{p}_{k,r}$
   satisfies the pointwise log-likelihood inequality
   $\log \mathring{p}_{k,r}(\mathbf{x}) \ge \frac{1}{k}\sum_{i=1}^k \log p^{(i)}(\mathbf{x})$
   at every point $\mathbf{x} \in \mathcal{X}$.
3. Conversely, for every $r \notin [0, 1]$ (including $r = \pm\infty$), there exist distinct
   positive densities $p^{(1)}, p^{(2)}$ and a point $\mathbf{x}$ where this log-likelihood
   inequality strictly fails (at disagreement points for $r < 0$ and at consensus points for $r > 1$).
4. For $k \ge 1$ multivariate Gaussian densities on $\mathbb{R}^d$, $Z_{k,r}$ admits an explicit
   closed-form expression when $r = 1/n$ ($n \in \mathbb{N} \setminus \{0\}$) or $r = 0$.

## Module Structure

- **`PaperLib.Analysis.PowerMean.Basic`** (reusable library module): defines the extended-order
  generalized power mean `Real.powerMean` for `r : EReal`, proves algebraic scaling and inversion
  laws, establishes limits as `r → 0`, `r → +∞`, and `r → -∞`, and proves the
  Hardy–Littlewood–Pólya power mean inequality and strict equality characterization across all
  `r < s` in `EReal` (Lemma 2.1).
- **`Papers.arxiv_2603_04204.Defs`**: defines `IsProbDensity`, `IsPosProbDensity`, canonical
  `linearPool` and `multiplicativePool` (Section 2.1, eqs. (1) and (3)), 1-to-1 recalls of the
  power mean limits and Hardy–Littlewood–Pólya inequality including the two-variable AM–GM–HM
  chain (Section 2.2, Lemma 2.1), `densityPowerMean`, `densityPowerMeanNorm`, and
  `normDensityPowerMean` (Definition 2.1, eqs. (8)–(10)), and log-domain `logsumexp` identities
  (Appendix A.3, eqs. (28)–(30)).
- **`Papers.arxiv_2603_04204.LikelihoodGuarantees`**: proves integrability and finiteness of
  $M_{k,r}$, the upper bounds $Z_{k,r} \le Z_{k,+\infty} \le k$ and $Z_{k,r} \le 1$ for $r \le 1$,
  well-definedness of $\mathring{p}_{k,r}$ and $\mathring{p}_{\text{mult}}$ as positive probability
  densities (Proposition 3.1, eqs. (11)–(14)), minimal-hypothesis forward and reverse KL variational
  optimality with $\mu$-a.e. minimizer uniqueness (`linearPool_minimizes_forward_kl`,
  `linearPool_forward_kl_eq_iff`, `multiplicativePool_minimizes_reverse_kl`,
  `multiplicativePool_reverse_kl_eq_iff`, Section 2.1, eqs. (2) and (4)), the Wisdom of Crowds
  log-likelihood inequality `wisdomOfCrowds_logLikelihood` for $r \in [0, 1]$ (Theorem 3.1,
  eqs. (15)–(19)), and an unconditional non-degenerate joint-hypothesis witness.
- **`Papers.arxiv_2603_04204.Counterexamples`**: proves the discrete `logsumexp` normalization
  identity (Appendix A.3, eq. (31)), `failureOfWisdomOfCrowds` for all `r ∉ [0, 1]` using
  symmetric unit-variance Gaussian densities $\mathcal{N}(\pm m, 1)$ at $x = m$ for $r < 0$
  (including the `m → +∞` divergence limit) and at $x = 0$ for $r > 1$ for arbitrary $m > 0$
  (Theorem 3.2, eq. (20), and Appendix C.1, eqs. (32)–(44)), as well as the explicit finite-alphabet
  counterexamples `discrete_counterexample_bot` ($r = -\infty$) and `discrete_counterexample_top`
  ($r = +\infty$) (Section 3.3 and Appendix C.2, eqs. (45)–(56)).
- **`Papers.arxiv_2603_04204.GaussianIntegrals`**: proves the multinomial expansion (Appendix D.1,
  Lemma D.1, eqs. (60)–(61)), closed-form normalizing constants
  `gaussian_densityPowerMeanNorm_inv_nat` and `gaussian_densityPowerMeanNorm_zero` for multivariate
  Gaussian densities on `EuclideanSpace ℝ (Fin d)` (Appendix D.1, Proposition D.1, eqs. (62)–(73),
  with corrected inverse precision `Q⁻¹`), convergent complex (`|a| < |b|`, `complex_binomial_tsum`)
  and real (`0 < b`, `|a| < b`, `real_binomial_tsum`) binomial power series (Appendix D.2,
  Lemma D.2, eqs. (74)–(75)), two-region pointwise binomial expansions for $k = 2$, and a
  non-degenerate $d = 2, k = 2$ witness.
- **`Papers.arxiv_2603_04204.Errata`**: provides compiling counterexamples under standard Lean
  axioms verifying the un-inverted precision matrix discrepancy in Proposition D.1 for both
  $r = 1/n$ (eq. (62)) and $r = 0$ (eq. (63)).
- **`Papers.arxiv_2603_04204`**: root umbrella module importing all paper modules.

## Formalization Notes

- **Un-inverted precision matrix in Proposition D.1 (Appendix D.1, eqs. (62)–(63) and (71)–(73),
  `uai2026-template.tex:998-1037` and `1058-1067`, `arXiv:2603.04204v1`)**: In the exponential
  factor of the normalizing constant $Z_{k,r}$ for $k \ge 1$ multivariate Gaussian densities
  $\mathcal{N}(\mu_i, \Sigma_i)$ on $\mathbb{R}^d$ (both $r = 1/n$ and $r = 0$), the quadratic form
  is printed with middle matrix $Q_k = \sum_{i=1}^k w_i \Sigma_i^{-1}$ rather than its matrix
  inverse $Q_k^{-1} = \bigl(\sum_{i=1}^k w_i \Sigma_i^{-1}\bigr)^{-1}$:
  $\exp(\tfrac{1}{2} b_k^\top Q_k b_k - \tfrac{1}{2} c_k)$ instead of
  $\exp(\tfrac{1}{2} b_k^\top Q_k^{-1} b_k - \tfrac{1}{2} c_k)$, where
  $b_k = \sum_{i=1}^k w_i \Sigma_i^{-1}\mu_i$, $c_k = \sum_{i=1}^k w_i \mu_i^\top \Sigma_i^{-1}\mu_i$,
  and $w_i = n_i / n$ (for $r = 1/n$) or $w_i = 1/k$ (for $r = 0$). In the proof
  (`uai2026-template.tex:1061`), $(Q_k^{-1} b_k)^\top Q_k (Q_k^{-1} b_k)$ is simplified to
  $b_k^\top Q_k b_k$ instead of $b_k^\top Q_k^{-1} b_k$. For $d = 1$, $k = 1$, $\mu_1 = 1$, and
  $\Sigma_1 = 2$ (so $Q_1 = 1/2$, $b_1 = 1/2$, $c_1 = 1/2$), the true normalizing constant is
  $Z_{1,1} = Z_{1,0} = 1$, whereas the printed formulas evaluate to $\exp(-3/16) \ne 1$. Both
  counterexamples are proved under standard Lean axioms in `Papers/arxiv_2603_04204/Errata.lean`
  (`Papers.arxiv_2603_04204.proposition_c1_uninverted_precision_counterexample` and
  `Papers.arxiv_2603_04204.proposition_c1_zero_uninverted_precision_counterexample`, where the
  `proposition_c1_*` prefix is retained from an earlier appendix numbering of Proposition D.1), and
  the repaired closed-form formulas with $Q_k^{-1}$ are proved in
  `Papers/arxiv_2603_04204/GaussianIntegrals.lean`
  (`Papers.arxiv_2603_04204.integral_prod_rpow_multivariateGaussianPDFReal`,
  `Papers.arxiv_2603_04204.gaussian_densityPowerMeanNorm_inv_nat`, and
  `Papers.arxiv_2603_04204.gaussian_densityPowerMeanNorm_zero`).
- **Index notation and domain conventions in Lemma D.2 (Appendix D.2, eqs. (74)–(75),
  `uai2026-template.tex:1080-1089`, `arXiv:2603.04204v1`)**: In the binomial series statement, the
  source introduces $a_1, a_2 \in \mathbb{R}$ before writing the condition $|a| < |b|$, prints a
  dummy exponent $k$ in place of the summation index $i$, and writes the final falling-factorial
  factor as $\alpha - i - 1$ instead of $\alpha - i + 1$. In
  `Papers/arxiv_2603_04204/GaussianIntegrals.lean`, we formalize Lemma D.2 using the generalized
  binomial coefficient `Ring.choose α i` in two complementary forms:
  `Papers.arxiv_2603_04204.complex_binomial_tsum` over $\mathbb{C}$ for all $|a| < |b|$ and
  arbitrary $\alpha \in \mathbb{C}$ with no sign restriction on $b$ (matching the paper's general
  real-or-complex exponent statement), and `Papers.arxiv_2603_04204.real_binomial_tsum` over
  $\mathbb{R}$ under the positivity assumption $0 < b$ and $|a| < b$ (so that the real powers
  $b^{\alpha - i}$ remain positive, as needed for the two-region pointwise density expansions
  `Papers.arxiv_2603_04204.densityPowerMean_two_eq_tsum_of_rpow_lt`,
  `Papers.arxiv_2603_04204.densityPowerMean_two_eq_tsum_of_rpow_gt`,
  `Papers.arxiv_2603_04204.densityPowerMean_two_eq_tsum_of_lt`, and
  `Papers.arxiv_2603_04204.densityPowerMean_two_eq_tsum_of_gt`).

## Scope & Verification

All mathematical definitions, lemmas, propositions, theorems, and counterexamples in
`arXiv:2603.04204v1` (Sections 2–3 and Appendices A.3, C, and D) are formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `sorry`. Section 4 and
Appendices A.1–A.2 and B.1–B.2 (empirical Deep Ensemble evaluations on CIFAR-100, DermaMNIST, and
IMDb, together with the Monte Carlo Gaussian illustrations in Appendix B's visual experiments) are
experimental plots rather than mathematical theorems.
