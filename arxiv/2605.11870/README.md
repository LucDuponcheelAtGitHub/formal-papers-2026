# Information-Theoretic Underpinning of Self-Supervised Learning by Clustering

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and derivations in Josef Kittler, Sara Atito, and Muhammad Awais, *Information theoretic underpinning of self-supervised learning by clustering* (`arXiv:2605.11870v1`, 2026). All formalized theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source of Josef Kittler, Sara Atito, and Muhammad Awais, *Information theoretic underpinning of self-supervised learning by clustering*, `arXiv:2605.11870v1`.

### 1. Sign and Scalar Factor in Cluster-Mean Gradients (Eqs. (4) and (5))

- **Compiled location**: Section 3 (Preliminaries), Eqs. (4) and (5) (`sec/S3Preliminaries.tex:43-51`).
- **Source statement**: Differentiating the Gaussian mixture posterior $P(y \mid \mathbf{z})$ (Eq. (1)) with respect to the cluster mean $\mathbf{w}_y$, Eq. (4) states
  $$\nabla_{\mathbf{w}_y} P(y \mid \mathbf{z}) = -\frac{1}{\tau} P(y \mid \mathbf{z})\bigl[1 - P(y \mid \mathbf{z})\bigr]\,(\mathbf{z} - \mathbf{w}_y),$$
  and Eq. (5) substitutes this into Eq. (3) ($\nabla_{\mathbf{w}_y} J = -\frac{Q(y \mid \mathbf{z})}{P(y \mid \mathbf{z})} \nabla_{\mathbf{w}_y} P(y \mid \mathbf{z})$) to obtain
  $$\nabla_{\mathbf{w}_y} J \propto \frac{1}{\tau} Q(y \mid \mathbf{z})\bigl[1 - P(y \mid \mathbf{z})\bigr]\,(\mathbf{z} - \mathbf{w}_y).$$
- **Note**: Since $\nabla_{\mathbf{w}_y} \left(-\frac{1}{\tau}\|\mathbf{z} - \mathbf{w}_y\|^2\right) = +\frac{2}{\tau}(\mathbf{z} - \mathbf{w}_y)$, the exact gradient of $P(y \mid \mathbf{z})$ carries a positive sign and factor $2$:
  $$\nabla_{\mathbf{w}_y} P(y \mid \mathbf{z}) = +\frac{2}{\tau} P(y \mid \mathbf{z})\bigl[1 - P(y \mid \mathbf{z})\bigr]\,(\mathbf{z} - \mathbf{w}_y).$$
  Consequently, the exact gradient of the $y$-th cross-entropy summand $-Q(y \mid \mathbf{z}) \log P(y \mid \mathbf{z})$ (Eq. (3)) carries the opposite (negative) sign:
  $$\nabla_{\mathbf{w}_y}\bigl(-Q(y \mid \mathbf{z}) \log P(y \mid \mathbf{z})\bigr) = -\frac{2}{\tau} Q(y \mid \mathbf{z})\bigl[1 - P(y \mid \mathbf{z})\bigr]\,(\mathbf{z} - \mathbf{w}_y)$$
  (so gradient descent $\mathbf{w}_y \leftarrow \mathbf{w}_y - \eta \nabla_{\mathbf{w}_y} J$ moves $\mathbf{w}_y$ toward $\mathbf{z}$). Moreover, when differentiating the full point KL divergence $\sum_{j=1}^K Q(j \mid \mathbf{z}) \log \frac{Q(j \mid \mathbf{z})}{P(j \mid \mathbf{z})}$ (including the partition denominator's dependence on $\mathbf{w}_y$) with $\sum_{j=1}^K Q(j \mid \mathbf{z}) = 1$, the gradient is $\frac{2}{\tau}\bigl[P(y \mid \mathbf{z}) - Q(y \mid \mathbf{z})\bigr]\,(\mathbf{z} - \mathbf{w}_y)$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2605_11870.counterexample_it4b_it4_gradient_sign` (`Papers/arxiv_2605_11870/Errata.lean`), instantiated on `EuclideanSpace ℝ (Fin 1)` with $K = 2$, $\tau = 1$, uniform priors $1/2$, $\mathbf{w}_0 = \mathbf{w}_1 = 0$, $\mathbf{z} = (1)$, and $Q = (1, 0)$.
  - Amended theorems: `hasGradientAt_gaussianPosterior`, `hasGradientAt_neg_mul_log_gaussianPosterior`, and `hasGradientAt_pointKLDiv_gaussianPosterior` (`Papers/arxiv_2605_11870/Preliminaries.lean`).

### 2. Constant and Simplex-Penalty Terms in the Partial Derivative of $\mathcal{L}(Q \parallel P)$ (Eq. (12))

- **Compiled location**: Section 4, Eq. (12) (`sec/regularisedEM.tex:54-60`).
- **Source statement**: Differentiating the simplex-penalised regularised objective in Eq. (10) with respect to $Q(y \mid \mathbf{z})$, Eq. (12) states
  $$\frac{d}{dQ} \mathcal{L}(Q \parallel P) = \log Q(y \mid \mathbf{z}) - \log P(y \mid \mathbf{z}) + \log \frac{1}{N} \sum_{j=1}^N Q(y \mid \mathbf{z}_j) + \sum_{y=1}^K \frac{1}{N}\sum_{j=1}^N Q(y \mid \mathbf{z}_j) + 1.$$
- **Note**: Differentiating Eq. (10) directly with respect to $Q(c \mid \mathbf{z}_m)$ gives
  $$\frac{\partial \mathcal{L}(Q \parallel P)}{\partial Q(c \mid \mathbf{z}_m)} = \log Q(c \mid \mathbf{z}_m) - \log P(c \mid \mathbf{z}_m) + \log\left(\sum_{j=1}^N Q(c \mid \mathbf{z}_j)\right) + \sum_{y=1}^K Q(y \mid \mathbf{z}_m) + 1.$$
  Comparing the two formulas, Eq. (12) omits the additive constant $\log N$ from $\log\left(\sum_{j=1}^N Q(c \mid \mathbf{z}_j)\right) = \log\left(\frac{1}{N}\sum_{j=1}^N Q(c \mid \mathbf{z}_j)\right) + \log N$ and writes the dataset-averaged sum $\sum_{y=1}^K \frac{1}{N}\sum_{j=1}^N Q(y \mid \mathbf{z}_j)$ in place of the sample simplex sum $\sum_{y=1}^K Q(y \mid \mathbf{z}_m)$. Because both $\log N$ and $\sum_{y=1}^K Q(y \mid \mathbf{z}_m) + 1$ are independent of the cluster index $c$, setting the exact partial derivative to zero still yields $Q(c \mid \mathbf{z}_m) Q(c) \propto P(c \mid \mathbf{z}_m)$, so the normalized inverse-prior update in Eq. (14) is unaffected.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2605_11870.counterexample_it6_regularisedKL_deriv` (`Papers/arxiv_2605_11870/Errata.lean`), for $N = 2$, $K = 2$, and $Q(y \mid \mathbf{z}_j) = P(y \mid \mathbf{z}_j) = 1/2$.
  - Amended theorems: `hasDerivAt_regularisedKL_entry`, `stationary_regularisedKL_iff`, and `normalized_inversePrior_of_proportional` (`Papers/arxiv_2605_11870/RegularisedEM.lean`).

### 3. Placement of $K$ in the Partition-Function Jensen Inequality (Eq. (18))

- **Compiled location**: Section 5, Eq. (18) (`sec/relationship.tex:38-42`).
- **Source statement**: Applying Jensen's inequality to $\sum_{i=1}^K \exp\{\mathbf{z}^T\mathbf{w}_i / \tau_T\}$, Eq. (18) writes
  $$\sum_{i=1}^K \exp\{\mathbf{z}^T\mathbf{w}_i/\tau_T\} \ge K \exp\left\{\mathbf{z}^T\frac{1}{K}\sum_{i=1}^K \mathbf{w}_i/\tau_T\right\} = \exp\{K \mathbf{z}^T\bar{\mathbf{w}}/\tau_T\}.$$
- **Note**: In the rightmost expression of Eq. (18), the factor $K$ is placed inside the argument of $\exp$ rather than multiplying $\exp(\mathbf{z}^T\bar{\mathbf{w}}/\tau_T)$. The subsequent step in Eq. (20) (`sec/relationship.tex:53`, $k \exp 0 = K$) uses the intended expression $K \exp\{\mathbf{z}^T\bar{\mathbf{w}}/\tau_T\}$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2605_11870.counterexample_it16_exponent_factor` (`Papers/arxiv_2605_11870/Errata.lean`), instantiated on `EuclideanSpace ℝ (Fin 1)` with $K = 2$, $\tau_T = 1$, $\mathbf{w}_0 = \mathbf{w}_1 = (1)$, and $\mathbf{z} = (1)$, where $2 e^1 < e^2$.
  - Amended theorems: `partition_jensen_le` and `partition_jensen_le_of_centered` (`Papers/arxiv_2605_11870/Relationship.lean`).

### 4. Explicit Temperature Factor in the Gaussian-to-Softmax Reduction (Eq. (6))

- **Compiled location**: Section 3 (Preliminaries), Eqs. (1) and (6) (`sec/S3Preliminaries.tex:10-12, 58-62`).
- **Note**: Expanding the exponent $-\|\mathbf{z} - \mathbf{w}_y\|^2 / \tau$ of the Gaussian posterior in Eq. (1) yields $-\|\mathbf{z}\|^2/\tau + 2\mathbf{z}^T\mathbf{w}_y/\tau - \|\mathbf{w}_y\|^2/\tau$. When cluster weight vectors share a common norm and priors are uniform, the terms independent of $y$ cancel, leaving a softmax posterior with logits $\mathbf{z}^T\mathbf{w}_y / (\tau / 2)$. Eq. (6) writes $\exp(\mathbf{z}^T\mathbf{w}_y / \tau)$, implicitly absorbing the factor of $2$ into the temperature parameter $\tau$.
- **Formalization**: `Papers.arxiv_2605_11870.gaussianPosterior_eq_softmaxPosterior` (`Papers/arxiv_2605_11870/Preliminaries.lean`) keeps this factor explicit by stating exact equality between `gaussianPosterior` at temperature $2\tau$ and `softmaxPosterior` at temperature $\tau$.

## Source & Attribution

- **Title**: *Information theoretic underpinning of self-supervised learning by clustering*
- **Author(s)**: Josef Kittler, Sara Atito, Muhammad Awais
- **Copyright**: Copyright © 2026 Josef Kittler, Sara Atito, Muhammad Awais (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11870 (`arXiv:2605.11870v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the complete mathematical content of the compiled source (`main.tex` and included sections `sec/S1Intro.tex` through `sec/S6Conclusions.tex` of `arXiv:2605.11870v1`):

1. **Gaussian Mixture Posteriors, Softmax Reduction, and KL Distillation (`Preliminaries.lean`)**:
   - Isotropic Gaussian mixture density $p(z)$ on $\mathbb{R}^d$ (integrating to $1$ for $\beta = (\sqrt{\pi \tau})^d$) and student cluster assignment posterior $P(y \mid z)$ (Eq. (1)).
   - Reduction of the Gaussian mixture posterior at temperature $2\tau$ to the inner-product softmax posterior (Eq. (6)) at temperature $\tau$ (making explicit the factor of $2$ absorbed into $\tau$ in Eq. (6)) when cluster weight vectors share a common Euclidean norm (such as unit vectors on a hypersphere) and cluster priors are uniform.
   - Dataset Kullback-Leibler divergence distillation objective $J_{\mathrm{KL}}(Q \parallel P)$ (Eq. (2)), its decomposition into negative conditional entropy and cross-entropy, non-negativity, and unique minimizer characterization $J_{\mathrm{KL}}(Q \parallel P) = 0 \iff Q = P$ (Eq. (7)).
   - Exact gradients with respect to cluster mean vectors $w_y$ (Eqs. (3)–(5)), including the corrected gradient formulas documented in `## Formalization Notes`.

2. **Regularised KL Divergence and Inverse-Prior Teacher Updates (`RegularisedEM.lean`)**:
   - Empirical cluster prior $Q(y) = \frac{1}{N}\sum_{j=1}^N Q(y \mid z_j)$ (Eq. (8)) and its Shannon entropy upper bound $H(Q) \le \log K$ with equality if and only if $Q(y) = 1/K$ for every cluster $y$.
   - Unconstrained and simplex-penalised entropy-regularised KL divergence objectives (Eqs. (9)–(10)) and invariance of the difference $\mathcal{L}(Q \parallel P) - L_{\mathrm{CE}}(Q, P)$ with respect to student parameters (Eq. (11)).
   - Exact coordinate partial derivatives (Eq. (12)), stationarity equivalence (Eq. (13)), and closed-form simplex-normalized inverse-prior teacher assignment update $Q(y \mid z_i) \propto P(y \mid z_i) / Q(y)$ (Eqs. (14)–(16)).

3. **Jensen-Inequality Bridge to DINO Centering (`Relationship.lean`)**:
   - Expanded softmax inverse-prior teacher assignment (Eq. (17)).
   - Jensen lower bounds for the exponential function on the cluster partition sum $\sum_{i=1}^K \exp(\langle x, w_i \rangle / \tau) \ge K \exp(\langle x, \bar{w} \rangle / \tau)$ (Eqs. (18)–(19)), its specialization to $K$ for centered weight vectors $\bar{w} = 0$ (Eq. (20)), and the dataset exponential average $\frac{1}{N}\sum_{j=1}^N \exp(\langle z_j, w_y \rangle / \tau) \ge \exp(\langle \bar{z}, w_y \rangle / \tau)$ (Eq. (21)), together with strict equality characterizations.
   - Two-step Jensen approximation (Eq. (22)) and simplex normalization yielding the DINO feature-centered softmax distribution (Eq. (23)), equivalence between feature centering and logit centering, and a non-degenerate intended-domain instantiation in `EuclideanSpace ℝ (Fin 2)`.

4. **Source Statement Discrepancies (`Errata.lean` and `## Formalization Notes`)**:
   - Concrete Euclidean counterexamples to the literal signs/constants in three source equations (Eqs. (4)–(5), Eq. (12), and Eq. (18)).

Heuristic algorithmic commentary in the preprint (neural network architecture choices, exponential moving average momentum schedules, and qualitative comparisons of training dynamics across DINO, SwAV, and BYOL) is discursive and lies outside the scope of formal mathematical statements.

## Module Map

| Module | File | Summary |
|:--- |:--- |:--- |
| `Papers.arxiv_2605_11870.Preliminaries` | `Papers/arxiv_2605_11870/Preliminaries.lean` | Gaussian mixture posteriors, softmax reduction, KL distillation, and cluster-mean gradients |
| `Papers.arxiv_2605_11870.RegularisedEM` | `Papers/arxiv_2605_11870/RegularisedEM.lean` | Empirical cluster priors, entropy regularization, coordinate derivatives, and inverse-prior updates |
| `Papers.arxiv_2605_11870.Relationship` | `Papers/arxiv_2605_11870/Relationship.lean` | Two-step Jensen derivation of DINO centering, logit centering, and non-vacuity witness |
| `Papers.arxiv_2605_11870.Errata` | `Papers/arxiv_2605_11870/Errata.lean` | Concrete Euclidean counterexamples for the three equation discrepancies in `## Formalization Notes` |
