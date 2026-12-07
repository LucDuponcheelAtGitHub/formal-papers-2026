# Minimax Rates for Learning Smooth Populations of Parameters (`arXiv:2610.04135`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of JungHo Lee and Edward H. Kennedy, *Minimax Rates for Learning Smooth
Populations of Parameters* (`arXiv:2610.04135`), proving every definition, assumption, proposition,
lemma, theorem, and corollary in `main.tex` under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Minimax Rates for Learning Smooth Populations of Parameters*
- **Author(s)**: JungHo Lee, Edward H. Kennedy
- **Copyright**: Copyright © 2026 JungHo Lee, Edward H. Kennedy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04135 (`arXiv:2610.04135v2`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem and lemma in `Papers.arxiv_2610_04135` and its supporting `PaperLib` modules
  is proved completely with zero `sorry`s under **standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`).
- All paper-specific declarations live inside `namespace Papers.arxiv_2610_04135` and are
  re-exported by `Papers/arxiv_2610_04135.lean`.

## Module Map

### Paper Modules (`Papers/arxiv_2610_04135/`)

| Module | Source Correspondence | Summary |
|:--- |:--- |:--- |
| `BernsteinDurrmeyer.lean` | Sections 3.1, 4.1 (`eq:binomial_mixture`, `eq:bernstein_durrmeyer`, `lem:bernstein_durrmeyer_eigen`, `prop:singular_system`) | Binomial mixture operator, discrete inner product, Bernstein–Durrmeyer operator, Derriennic's eigenbasis theorem, and discrete Hahn polynomial singular system. |
| `Setup.lean` | Sections 2, 3.1, 3.3, and 5 (`sec:setup`, `eq:binomial_mixture`, `eq:discrete_uniform`, `eq:g_constraints`, `eq:chi_squared_bound_squared`, `eq:bernstein_durrmeyer`) | Hölder density class $\mathcal{H}^s(L, p_{\max})$, binomial mixture model, pointwise $L^1$ minimax risk, Le Cam two-point $\chi^2$ lower bound, and indistinguishable-law lower bound. |
| `Perturbation.lean` | Section 3.1 and Appendix B (`lem:legendre_block`, `lem:inverse_eig_ratio`, `eq:proof_uniform_legendre_bound`, `eq:proof_tapered_legendre_derivative`) | Optimal $L^2$ perturbation weights, tapered Legendre polynomials, localized Legendre block bounds, and Bernstein–Durrmeyer inverse-eigenvalue ratio bounds. |
| `HomogeneousEstimator.lean` | Sections 4.1–4.2 (`prop:singular_system`, `def:legendre_hahn_estimator`, `lem:filtered_legendre`, `thm:upper_bound`) | Hahn–Legendre singular system, smooth dyadic cutoff, homogeneous Legendre–Hahn series estimator, filtered Legendre $L^\infty$ bound, and pointwise risk upper bound. |
| `HomogeneousLowerBound.lean` | Section 3.2 (`assm:constants_homo`, `lem:localized_block_comparison`, `lem:operator_bound`, `lem:holder_bound`, `thm:stat_lower_bound`) | Admissible homogeneous constants, localized block comparison, operator and Hölder norm bounds, and intermediate-$t$ statistical minimax lower bound. |
| `HomogeneousCombinedLowerBound.lean` | Sections 3.3–3.4 (`lem:trial_perturbation`, `thm:trial_lower_bound`, `cor:lower_bound_bias_variance`) | Small-$t$ zero-operator perturbation, trial-limited minimax lower bound, and combined bias–variance lower bound. |
| `HomogeneousMinimax.lean` | Sections 3 & 4.3 (`cor:minimax_rate`, `cor:simplified_minimax_rate`, `thm:fundamental_lower_bound`) | Homogeneous minimax rate, closed-form three-regime rate across $t \le \log n$, $\log n < t < n^{2/(2s+1)}$, and $t \ge n^{2/(2s+1)}$, and fundamental lower bound. |
| `HeterogeneousLowerBound.lean` | Section 5 & Appendix A (`prop:aggregate_eigendecomposition`, `assm:constants_hetero`, `lem:heterogeneous_perturbation`, `lem:heterogeneous_operator_bound`, `cor:heterogeneous_statistical_lower_bound`, `cor:heterogeneous_trial_lower_bound`, `thm:heterogeneous_lower_bound`) | Aggregate Bernstein–Durrmeyer operator and eigendecomposition, admissible heterogeneous constants, and heterogeneous statistical, trial, and combined minimax lower bounds. |
| `HeterogeneousEstimator.lean` | Section 5 & Appendix B (`eq:legendre_coeff_estimator_het`, `def:heterogeneous_estimator`, `thm:heterogeneous_upper_bound`, `cor:heterogeneous_minimax_rate`) | Inverse-information-weighted Legendre–Hahn series estimator, heterogeneous pointwise risk upper bound, and heterogeneous minimax rate. |
| `PolynomialTrialProfile.lean` | Section 5 & Appendix B (`cor:polynomial_trial_profile`) | Minimax rate $n^{-s / (2s + 2\beta + 1)}$ under polynomially decreasing trial counts $t_{[i]} \asymp (n / i)^{1 / \beta}$. |

### Supporting Library Modules (`PaperLib/`)

| Module | Summary |
|:--- |:--- |
| `PaperLib/Analysis/Approximation/AlgebraicJackson.lean` | Hölder spaces $C^s([0, 1])$ and algebraic Jackson polynomial approximation on $[0, 1]$. |
| `PaperLib/Analysis/OrthogonalPolynomials/LegendreMehler.lean` | Mehler integral representations, Fejér–Szegő positivity, and filtered Legendre kernel positivity. |
| `PaperLib/Analysis/OrthogonalPolynomials/LegendreAsymptotics.lean` | Szegő interior asymptotic for shifted orthonormal Legendre polynomials and boundary derivative bounds. |
