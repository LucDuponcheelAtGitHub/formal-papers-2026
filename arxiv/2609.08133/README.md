# Sparse Data Augmentation for Optimization with Provable Guarantees (`arXiv:2609.08133v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Sparse Data Augmentation for Optimization with Provable Guarantees* by Behrooz Tahmasebi and Melanie Weber (`arXiv:2609.08133v2`, IEEE Conference on Decision and Control, 2026).

## Formalization Notes

This document records one mathematical statement discrepancy encountered when formalizing `arXiv:2609.08133v2` (*Sparse Data Augmentation for Optimization with Provable Guarantees*, Behrooz Tahmasebi and Melanie Weber).

### 1. Constrained Optimality Gap vs. Unprojected Iterates in Theorem 3.5 / Theorem B.12 / Corollary B.13

- **Source location**: `main.tex` (`arXiv:2609.08133v2`), Assumption 3.4 (`\label{ass:initial-gap}`, lines `863–875`), Theorem 3.5 (`\label{thm:main}`, lines `877–922`), Theorem B.12 (`\label{thm:app-main}`, lines `2203–2271`), and Corollary B.13 (`\label{cor:app-main-complexity}`, lines `2273–2301`).
- **Note**:
  In Section 2 (line `491`) and Section 3 (`\label{ass:gradient-rkhs}`, lines `687–720`; `\label{ass:initial-gap}`, lines `863–875`), the optimization domain is written as a subset $\Theta \subseteq \mathbb{R}^p$, and Assumption 3.4 bounds the domain-restricted initial optimality gap
  \[
    \mathcal{R}_n^S(\theta_0) - \inf_{\theta \in \Theta} \mathcal{R}_n^S(\theta) \le \Delta.
  \]
  Meanwhile, Algorithm 1 (`\label{alg:sparse-aug}`, lines `629–649`) performs unprojected gradient steps $\theta_{t+1} = \theta_t - \eta_t \nabla \mathcal{R}_n^S(\theta_t)$, and the proof of Theorem B.12 in Appendix B.8 (lines `2232–2249`) invokes the unconstrained nonconvex gradient descent rate (Lemma B.11) using the global infimum $\mathcal{R}_n^S(\theta_0) - \inf_{\theta \in \mathbb{R}^p} \mathcal{R}_n^S(\theta) \le \Delta$ and evaluates the uniform gradient bound of Theorem B.8 at $\widehat{\theta} = \theta_{\widehat{t}}$.

  When $\Theta \subsetneq \mathbb{R}^p$ is a proper subset and the unprojected trajectory $\{\theta_t\}_{t=0}^T$ is not assumed to remain inside $\Theta$, two issues can occur simultaneously even when $\Theta$ is compact, closed, and convex with $\theta_0 \in \mathrm{int}(\Theta)$ and every loss $\ell_i(z; \theta)$ is globally nonnegative and globally $L$-smooth on $\mathbb{R}^p$:
  1. Iterates $\theta_t$ (including the selected output $\widehat{\theta}$) can exit $\Theta$, so $\mathcal{R}_n^S(\theta_T)$ drops strictly below $\inf_{\theta \in \Theta} \mathcal{R}_n^S(\theta)$ and the telescoping bound $\frac{\eta}{2}\sum_{t=0}^{T-1} \|\nabla \mathcal{R}_n^S(\theta_t)\|^2 \le \mathcal{R}_n^S(\theta_0) - \mathcal{R}_n^S(\theta_T) \le \Delta$ no longer follows from $\mathcal{R}_n^S(\theta_0) - \inf_{\theta \in \Theta} \mathcal{R}_n^S(\theta) \le \Delta$.
  2. Consequently, both membership $\widehat{\theta} \in \Theta$ (`\label{eq:epsilon-stationarity}`, line `565`) and the unconstrained gradient-norm bounds $\|\nabla \mathcal{R}_n^G(\widehat{\theta})\| \le \sqrt{2 L \Delta / T} + C_{\mathcal{H}} B_{\mathcal{H}} \sqrt{\frac{8}{3m}\log(2|G|/\delta)}$ and $\|\nabla \mathcal{R}_n^G(\widehat{\theta})\| \le \varepsilon$ can fail for every sample $S \in G^m$.
- **Counterexample**:
  `Papers.arxiv_2609_08133.counterexample_thm_main_proper_subset` in `Papers/arxiv_2609_08133/Convergence.lean` constructs a concrete instance on the nontrivial group $G = S_2$ (`|G| = 2`) acting by coordinate permutation on $\mathcal{X} = \mathbb{R}^2$, an infinite-dimensional vector-valued Gaussian RKHS $\mathcal{H}$ over $\mathbb{R}^2$ with values in $\mathbb{R}^2$, the compact convex box $\Theta = [100, 100.1] \times [-1, 1] \subset \mathbb{R}^2$ with interior initial point $\theta_0 = (100.05, 0) \in \mathrm{int}(\Theta)$, and the globally nonnegative, globally $1$-smooth quadratic loss $\ell_1(z; \theta) = \frac{1}{200}\langle h_0(z), e_0 \rangle \theta_0^2 \ge 0$. All assumptions (`IsInvariantGradientRKHS` on $\Theta$ with $C_{\mathcal{H}} = 1$, $B_{\mathcal{H}} = 2$; global $1$-smoothness; domain-restricted initial gap $\le \Delta = 1/8$; and complexity thresholds $T = 4 \ge 8 L \Delta / \varepsilon^2$ and $m = 1000 \ge \frac{32 C_{\mathcal{H}}^2 B_{\mathcal{H}}^2}{3 \varepsilon^2}\log(2|G|/\delta)$ for $\varepsilon = 1/2$, $\delta = 1/2$) hold, yet for every $S \in G^m$ the trajectory exits $\Theta$ at $t = 1$, $\widehat{\theta} \notin \Theta$, and $\|\nabla \mathcal{R}_n^G(\widehat{\theta})\| > 0.97 > \varepsilon$, so the target event has probability $0 < 1 - \delta$.
- **Formalized resolutions**:
  `Papers/arxiv_2609_08133/Convergence.lean` proves both natural formulations matching the paper's proof:
  1. **Unconstrained formulation** ($\Theta = \mathbb{R}^p$, i.e., `Set.univ`, matching Appendix B.8 line `2239`): `oneShotSparseGD_convergence_univ` and `oneShotSparseGD_complexity_univ`.
  2. **Constrained formulation with trajectory invariance** ($\theta_t \in \Theta$ for all $0 \le t \le T$): `oneShotSparseGD_convergence` and `oneShotSparseGD_complexity` (under global $L$-smoothness), as well as `oneShotSparseGD_convergence_convex` and `oneShotSparseGD_complexity_convex` (requiring $L$-Lipschitz gradients only on a convex set $\Theta$, matching `\label{eq:smoothness}`).

## Source & Attribution

- **Title**: *Sparse Data Augmentation for Optimization with Provable Guarantees*
- **Author(s)**: Behrooz Tahmasebi, Melanie Weber
- **Copyright**: Copyright © 2026 Behrooz Tahmasebi, Melanie Weber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08133 (`arXiv:2609.08133v2`); IEEE Conference on Decision and Control (CDC) 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2609_08133/` and its supporting `PaperLib` modules are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture hypotheses:

- **Problem formulation, smoothness, and structural assumptions** (Section 2 and Section 3.1): empirical risk $\mathcal{R}_n$, fully group-augmented risk $\mathcal{R}_n^G$, sparsely augmented risk $\mathcal{R}_n^S$, preservation of $L$-Lipschitz gradients under group averaging, $\varepsilon$-stationarity, Algorithm 1 (one-shot sparse gradient descent), and Assumption 3.1 (`IsInvariantGradientRKHS`) together with its invariant-kernel constructor and concrete non-vacuity witness.
- **Spectral approximation and uniform gradient transfer** (Section 3.2 and Appendices B.1–B.6): orthogonal projection properties of $\Pi_G$ (Lemma B.1), isotypic block-supremum spectral bounds over canonical unitary irreducible representations, Tropp's rectangular complex Matrix Bernstein inequality (Lemma B.2), high-probability $\mathcal{O}(\sqrt{m^{-1}\log(|G|/\delta)})$ spectral concentration of $\Pi_S - \Pi_G$ simultaneously across all unitary representations of $G$ (Proposition 3.2 / Theorem B.3), uniform point-evaluation bounds and normalized diagonal spectral-mixture kernels (Lemma B.6, Remark B.7), and uniform sparse-to-full gradient approximation over $\Theta$ (Theorem 3.3 / Theorem B.8).
- **Convergence and group-oracle complexity of one-shot sparse GD** (Section 3.3 and Appendices B.7–B.8): smooth nonconvex descent and minimum-gradient-norm rates (Lemmas B.10–B.11), high-probability stationarity convergence and $\mathcal{O}(C_{\mathcal{H}}^2 B_{\mathcal{H}}^2 \varepsilon^{-2}\log(|G|/\delta))$ group-oracle complexity (Assumption 3.4, Theorem 3.5, Theorem B.12, Corollary B.13) in unconstrained (`Θ = Set.univ`), trajectory-invariant constrained, and convex-$\Theta$ restricted-smoothness forms, plus a joint $S_3$ non-vacuity witness (`exists_oneShotSparseGD_convergence_perm3`). See `## Formalization Notes` for a statement note regarding trajectory invariance on proper subsets $\Theta \subsetneq \mathbb{R}^p$.
- **Classical baselines and Section 5 regression model** (Section 5 and Appendix B.9): full-group gradient descent (`fullGroupGD`) and streaming mini-batch group-SGD (`streamingGroupSGD`, Proposition B.14) convergence and complexity guarantees, together with the mathematical components of the Section 5 $S_6$ coordinate-permutation sum regression model (`permSumTarget`, `gaussianScalarKernel`, `factorizedKernelPredictor`, `permTestRisk`), permutation invariance, unitary action on the Gaussian RKHS, and strict nonconvexity of the factorized predictor and squared-loss empirical risk. Only the empirical trajectory curves in Figure 1 are numerical simulation outputs rather than theorem statements.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_08133.lean` | Top-level umbrella re-exporting all modules of the formalization |
| `Papers/arxiv_2609_08133/AugmentedRisk.lean` | $\mathcal{R}_n$, $\mathcal{R}_n^G$, $\mathcal{R}_n^S$, $L$-smoothness, $\varepsilon$-stationarity, Algorithm 1 (`oneShotSparseGD`), Assumption 3.1 (`IsInvariantGradientRKHS`) |
| `Papers/arxiv_2609_08133/UniformGradient.lean` | Operator gradient identity and Theorem 3.3 / Theorem B.8 (`uniform_gradient_approximation*`) |
| `Papers/arxiv_2609_08133/Convergence.lean` | Lemmas B.10–B.11, Assumption 3.4, Theorem 3.5 / Theorem B.12, Corollary B.13, proper-subset counterexample, $S_3$ witness |
| `Papers/arxiv_2609_08133/Baselines.lean` | Full-group GD and streaming group-SGD (Proposition B.14) convergence and complexity baselines |
| `Papers/arxiv_2609_08133/SumRegression.lean` | Section 5 $S_6$ permutation-invariant sum regression, Gaussian RKHS unitarity, and nonconvexity |

### Supporting `PaperLib` Modules

- `PaperLib.Probability.Concentration.ComplexMatrixBernstein`: Tropp's rectangular complex Matrix Bernstein inequality (`Matrix.complex_matrix_bernstein_norm`).
- `PaperLib.RepresentationTheory.Rep.UnitaryGroupAverage`: finite-group unitary averaging projections and deterministic isotypic block-supremum spectral bounds (`Representation.norm_sampleGroupAverage_sub_fullGroupAverage_le`).
- `PaperLib.Probability.Concentration.GroupAverageConcentration`: product uniform group sampling and high-probability spectral concentration (`Representation.measureReal_norm_sampleGroupAverage_sub_fullGroupAverage_le`).
- `PaperLib.Analysis.ReproducingKernel.InvariantKernel`: vector-valued RKHS uniform evaluation bounds, unitary pullback representations, and normalized diagonal spectral-mixture kernels.
