# Consistency of the Bayesian Information Criterion for Model Selection in Exploratory Factor Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of Hien Duy Nguyen and Kei Hirose, *Consistency of the Bayesian Information Criterion for Model Selection in Exploratory Factor Analysis* (`arXiv:2604.07998v1`).

## Source & Attribution

- **Title**: *Consistency of the Bayesian Information Criterion for Model Selection in Exploratory Factor Analysis*
- **Author(s)**: Hien Duy Nguyen, Kei Hirose
- **Copyright**: Copyright © 2026 Hien Duy Nguyen, Kei Hirose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.07998v1 (`arXiv:2604.07998v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, propositions, lemmas, theorems, corollaries, and structural remarks in the paper are formalized inside `namespace Papers.arxiv_2604_07998` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Structured factor-analysis covariance classes (`Defs.lean`, `CovarianceCompactness.lean`)**: compact loading classes $\mathcal{L}_k$, diagonal and spherical error-covariance classes $\mathcal{P}_{\mathrm{diag}}$ and $\mathcal{P}_{\mathrm{sph}}$, model covariance classes $\mathcal{F}_k$, finite union $\mathcal{K} = \bigcup_{k=1}^m \mathcal{F}_k$, uniform Loewner eigenvalue bounds $\underline{\psi} I_p \preceq \Sigma \preceq (M^2 + \overline{\psi}) I_p$, uniform inverse bounds, and Lipschitz continuity of matrix inversion on $\mathcal{K}$.
- **Mean profiling, population KL criterion & singular geometry (`LikelihoodAndPopulation.lean`)**: unique maximization of the Gaussian quasi-likelihood $\ell_n(\mu, \Sigma)$ at the sample mean $\bar{X}_n$, attainment of $T_{k,n} = \sup_{\Sigma \in \mathcal{F}_k} \widetilde{\ell}_n(\Sigma)$, identification of the population cross-entropy $Q(\Sigma)$ with Gaussian Kullback–Leibler divergence, expected one-observation log-likelihood $\mathbb{E}[\ell_1(\mu, \Sigma)] = \Gamma(\mu, \Sigma)$, specialization under correct specification $\Sigma_0 \in \mathcal{F}_{k_0}$, and local singular perturbation identities in loading space.
- **Iterated-logarithm and empirical-process bounds (`EmpiricalBounds.lean`)**: almost-sure rates $\|\bar{X}_n - \mu_0\| = O(\sqrt{\log\log n / n})$ and $\|S_n - \Sigma_0\|_F = O(\sqrt{\log\log n / n})$ under finite fourth moment, and uniform approximation $\sup_{\Sigma \in \mathcal{S}} |\widetilde{\ell}_n(\Sigma) - n Q(\Sigma)| = O(\sqrt{n \log\log n})$ almost surely on compact subsets $\mathcal{S} \subset \mathbb{S}_{++}^p$.
- **Likelihood comparisons (`LikelihoodComparisons.lean`)**: linear empirical likelihood loss $T_{k,n} - U_n = -(V_* - V_k)n + o(n)$ almost surely for suboptimal models $k \notin K_*$, and $0 \le T_{k,n} - U_n \le C_k \log\log n$ eventually almost surely for globally optimal models $k \in K_*$ under common pseudo-true set `(M2)` and local quadratic margin `(M3)`.
- **Strong model-selection consistency (`MainConsistency.lean`)**: almost-sure convergence $\widehat{q}_n \to q_*$ under general penalty conditions `(P1)`–`(P3)` and BIC, eventual model-index selection in $K_{**}$, dense exploratory families ($0 \le q \le q_{\max} \le p - 1$), sparse exploratory and confirmatory families, separable penalty systems $a_{k,n} = b_n c_k$ (covering CAIC, HBIC, Sclove's adjusted BIC, and power-logarithmic penalties $(\log n)^\alpha$ with $\alpha > 0$), and failure of `(P2)`–`(P3)` for constant AIC and Hannan–Quinn $d_k \log\log n$ penalties when exact overfits exist.
- **Quadratic margin, failure modes & non-vacuity witness (`PathologiesAndWitnesses.lean`)**: proof of the local quadratic margin around $\Sigma_0$ and automatic satisfaction of `(M2)`–`(M3)` under correct specification, explicit 1D (including uniqueness of $\sigma_+ > 1$) and $p \ge 2$ counterexamples illustrating failure of `(M2)` and `(M3)`, and a concrete $p = 2$ Rademacher product-measure witness satisfying all hypotheses and conclusions jointly.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2604_07998.lean`](Papers/arxiv_2604_07998/) | Umbrella module re-exporting all formalization components |
| [`Papers/arxiv_2604_07998/Defs.lean`](Papers/arxiv_2604_07998/Defs.lean) | Loewner orders, covariance classes, likelihoods, pseudo-true sets, `(M1)`–`(M3)`, `(P1)`–`(P3)`, complexity weights, and penalty definitions |
| [`Papers/arxiv_2604_07998/CovarianceCompactness.lean`](Papers/arxiv_2604_07998/CovarianceCompactness.lean) | Compactness of $\mathcal{F}_k$ and $\mathcal{K}$, Loewner eigenvalue bounds, inverse Lipschitz continuity, and attainment |
| [`Papers/arxiv_2604_07998/LikelihoodAndPopulation.lean`](Papers/arxiv_2604_07998/LikelihoodAndPopulation.lean) | Mean profiling, Gaussian KL divergence identity, correct-specification specialization, and singular geometry |
| [`Papers/arxiv_2604_07998/EmpiricalBounds.lean`](Papers/arxiv_2604_07998/EmpiricalBounds.lean) | Almost-sure LIL bounds for $\bar{X}_n$ and $S_n$ and uniform empirical-process approximation on compact sets |
| [`Papers/arxiv_2604_07998/LikelihoodComparisons.lean`](Papers/arxiv_2604_07998/LikelihoodComparisons.lean) | Linear likelihood loss for suboptimal models and $O(\log\log n)$ overfitting bound on $K_*$ |
| [`Papers/arxiv_2604_07998/MainConsistency.lean`](Papers/arxiv_2604_07998/MainConsistency.lean) | Strong consistency of penalized selection, BIC, dense/sparse families, separable penalties, and AIC/HQ failure |
| [`Papers/arxiv_2604_07998/PathologiesAndWitnesses.lean`](Papers/arxiv_2604_07998/PathologiesAndWitnesses.lean) | Local quadratic margin under correct specification, `(M2)`/`(M3)` failure counterexamples, and joint witness |
