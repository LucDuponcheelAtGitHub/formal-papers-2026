# Better Privacy Guarantees for Larger Groups (`arXiv:2607.14406v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jack Fitzsimons, *Better Privacy Guarantees for Larger Groups*
(`arXiv:2607.14406v1`, July 15, 2026). All definitions, propositions, lemmas, theorems, and
corollaries are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Jack Fitzsimons, *Better Privacy Guarantees for Larger Groups* (`arXiv:2607.14406v1`, 2026).

None.

## Source & Attribution

- **Title**: *Better Privacy Guarantees for Larger Groups*
- **Author(s)**: Jack Fitzsimons
- **Copyright**: Copyright © 2026 Jack Fitzsimons (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14406 (`arXiv:2607.14406v1`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, boundary analyses, upper-bound constructions, and
mechanism-independent lower bounds in `arXiv:2607.14406v1` for count-dependent group-wise
zero-concentrated differential privacy (zCDP) on partitioned histograms under add-or-remove-one
record adjacency:

- **Problem formulation & zero-count boundary repair** (`Problem.lean`): partitioned multiset
  counts (`groupCount`), single-record adjacency (`NeighborInGroup`, `NeighborDataset`),
  bidirectional all-orders count-dependent $v$-group-wise zCDP (`IsGroupZCDP`) with measurable
  post-processing, independent product composition, and adaptive Markov-kernel composition,
  impossibility of the unmodified strict and weak zero-count relative-error conditions, and
  feasibility of the data-independent $1/2$ release at $r = 1$ with $v \equiv 0$.
- **Shifted-log Gaussian mechanism & utility/privacy calibration** (`Mechanism.lean`): quantile
  calibration $\sigma = \Phi^{-1}(1/2 + r_0 / (2(1 + c)))$, the zero-clipped shifted-log Gaussian
  histogram mechanism (`shiftedLogGaussianMechanism`), exact pre-clipping expected absolute
  multiplicative error $\mathbb{E}\lvert \exp(\sigma Z - \sigma^2) - 1 \rvert = 2\Phi(\sigma) - 1$
  and strict global optimality of the drift $a = \sigma^2$, closed-form all-pair Rényi divergence,
  count-dependent budget $v(n) = \frac{1}{2\sigma^2 n^2} + O(n^{-3})$, and the $c = 1$ default
  specialization.
- **Pathwise zCDP group privacy & two-count lower bound** (`TwoCountLower.lean`): inductive
  Hölder-inequality quadratic group privacy $D_\alpha(P_0 \Vert P_k) \le \alpha k^2 \rho$ along
  chains, finite-sample and asymptotic $\Omega_r(n^{-2})$ lower bounds for every $0 < r < 1$, and
  exact optimality of the $1/128$ small-$r$ leading coefficient within the two-count
  Markov–Pinsker proof template.
- **Error–information inequality & many-count lower bounds** (`ManyCountLower.lean`): uniform
  $[-1/2, 1/2]$ dithering and Donsker–Varadhan Laplace comparison proving
  $I(J; Y) \ge H(J) - \log(2e(\mathbb{E}\lvert J - \widetilde{J}(Y) \rvert + 1/4))$, the general
  many-count lower bound for finitely supported priors on $\mathbb{N}$, and explicit finite and
  asymptotic uniform-prior bounds reaching $3/(2e^3)$ as $r \downarrow 0$.
- **Fine integer quantization & truncated Gaussian limits** (`Quantization.lean`): Shannon
  entropy, first-moment, and second-moment asymptotics for fine integer quantization of bounded,
  compactly supported, almost-everywhere continuous densities, plus exact mean, variance, and
  differential entropy formulas and $L \to \infty$ limits for symmetric truncated standard
  Gaussians on $[-L, L]$.
- **Truncated Gaussian prior lower bound, constant sandwich & main summary theorem**
  (`GaussianPriorLower.lean`): truncated-Gaussian many-count lower bound converging to
  $\pi/(4e^2)$ as $L \to \infty$, Gaussian entropy–variance optimality among continuous limiting
  priors, small-$r$ upper-bound limit $1/\pi$ along $(r_0(r), c(r)) = (r(1 - r), r)$, constant
  sandwich $\pi/(4e^2) \le C_\star \le 1/\pi$ (ratio $4e^2/\pi^2 < 3$), and the main optimal
  group-size rate theorem (`optimal_group_size_rate_summary`).
- **Failure of the unequal-variance Gaussian mechanism** (`HeteroscedasticFailure.lean`):
  exact variance criterion $\alpha s_Q^2 + (1 - \alpha) s_P^2 > 0$ for finite Rényi divergence
  between Gaussians at $\alpha > 1$, proving that $X_n \sim \mathcal{N}(n, r^2 n^2)$ meets
  positive-count relative accuracy yet has infinite reverse Rényi divergence at the $0 \leftrightarrow 1$
  edge for all $\alpha > 1$ and at every positive edge $n \leftrightarrow n + 1$ for
  $\alpha \ge (n + 1)^2 / (2n + 1)$.

## Module Map

- `Papers/arxiv-2607.14406.lean` — Root module re-exporting all formalization submodules.
- `Papers/arxiv-2607.14406/Problem.lean` — Definitions, composition, zero-count impossibility (`prop:zero`), and $r = 1$ endpoint (`prop:r-one`).
- `Papers/arxiv-2607.14406/Mechanism.lean` — Shifted-log Gaussian mechanism (`thm:main`, `cor:c1`) and exact pre-clipping calibration (`lem:l1`).
- `Papers/arxiv-2607.14406/TwoCountLower.lean` — Pathwise zCDP group privacy (`lem:pathwise-group`) and two-count lower bound (`prop:two-count-lower`).
- `Papers/arxiv-2607.14406/ManyCountLower.lean` — Error–information inequality (`lem:error-information`), many-count inequality (`thm:manycount`), and uniform-prior bounds (`cor:uniform-lower`).
- `Papers/arxiv-2607.14406/Quantization.lean` — Fine integer quantization (`lem:quantization`) and truncated normal asymptotics.
- `Papers/arxiv-2607.14406/GaussianPriorLower.lean` — Truncated Gaussian lower bound (`cor:smallr-lower`), constant sandwich, and main rate summary (`thm:summary`).
- `Papers/arxiv-2607.14406/HeteroscedasticFailure.lean` — Unequal-variance Gaussian divergence criterion (`lem:unequal-gaussian`) and mechanism failure analysis.
- `## Formalization Notes` — Source discrepancy notes (`None.`).
