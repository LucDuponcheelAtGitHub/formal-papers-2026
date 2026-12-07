# AdamX: Cosine Similarity Meets Gradient Descent (`arXiv:2609.11867v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical definitions, algorithms, and online convex optimization
(OCO) regret guarantees from Francisco Caldas, Ruben Belo, and Cláudia Soares,
*AdamX: Cosine similarity meets gradient descent* (`arXiv:2609.11867v1`).

## Source & Attribution

- **Title**: *AdamX: Cosine similarity meets gradient descent*
- **Author(s)**: Francisco Caldas, Ruben Belo, Cláudia Soares
- **Copyright**: Copyright © 2026 Francisco Caldas, Ruben Belo, Cláudia Soares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.11867 (`arXiv:2609.11867v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, algorithmic constructions, and regret bounds in Sections 2 and 3 of
`arXiv:2609.11867v1` are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section 2 (Method & Algorithm 1)**: Stabilized cosine similarity $c_t \in [-1, 1]$, the
  multiplicative alignment controller $\gamma_t = \exp(\lambda c_t) \in [e^{-\lambda}, e^{\lambda}]$,
  reduction to AMSGrad at $\lambda = 0$, the full momentum-based AdamX state transition
  (`AdamXParams`, `AdamXState`, `adamXStep`, `adamXRun`), and coordinate-wise monotonicity of the
  second-moment envelope $\tilde{v}_t$.
- **Section 3 (Algorithm 2 & OCO Regret Guarantees)**:
  - Weighted diagonal inner products, norms, and variable-metric convex projections on
    `EuclideanSpace ℝ (Fin d)` (`diagWeightedProj`), including the variational inequality
    characterization and equivalence between weighted-distance projection and composite
    linear-quadratic minimization.
  - **Lemma 1** (`oneStep_adaptive_proj_bound`, `oneStep_adaptive_proj_bound_H`): One-step adaptive
    projected-gradient inequality in both the $A_t = H_t / q_t$ and $(H_t, q_t)$ forms.
  - **Theorem 1** (`convex_oco_regret_metric_bound`, `convex_oco_regret_explicit_bound`,
    `convex_oco_regret_le_const_mul_sqrt`, `convex_oco_regret_isBigO`): Metric-dependent and
    explicit $O(\sqrt{T})$ convex OCO regret bounds under Assumption 1
    (`BoundedDomainAndGradients`) with step-size schedule $\alpha_t = \eta / \sqrt{t}$.
  - **Remark 1** (`alignment_constant_factorization`, `alignment_constant_mono`): Linear
    $e^{\lambda}$ scaling and monotonicity in the alignment parameter $\lambda \ge 0$.
  - **Proposition 1** (`variation_dependent_regret_raw_alignment`): Variation-dependent regret
    bound for raw alignment-scaled step sizes $r_t = \alpha_t \gamma_t$ in terms of the positive
    part $(A_t - A_{t-1})_+$.
  - **Momentum decomposition & bias bound** (`inner_subgrad_momentum_decomp`,
    `sum_momentum_bias_le_l1`): Separation of the first-moment direction $\hat{m}_t$ and the
    $\ell_1$ momentum-bias bound $D_\infty \sum_{t=1}^T \|g_t - \hat{m}_t\|_1$.

Section 4 of the preprint reports empirical training benchmarks on MNIST and CIFAR-10 and contains
no formal mathematical theorems.

## Module Map

- `Papers/arxiv_2609_11867.lean`: Top-level module re-exporting the formalization.
- `Papers/arxiv_2609_11867/Defs.lean`: Cosine alignment controller, full AdamX optimizer
  (`Algorithm 1`), diagonal weighted metrics and convex projections, AdamX-OCO (`Algorithm 2`),
  regret, subgradient sequences, and standing boundedness assumptions (`Assumption 1`).
- `Papers/arxiv_2609_11867/OneStep.lean`: Weighted polarization and Young inequalities, one-step
  adaptive projected-gradient bound (`Lemma 1`), iterate feasibility, and envelope monotonicity.
- `Papers/arxiv_2609_11867/Regret.lean`: Second-moment and step-size envelope bounds, convex OCO
  regret (`Theorem 1`), alignment scaling (`Remark 1`), raw-alignment variation-dependent regret
  (`Proposition 1`), momentum-bias bound, and a 1D intended-domain non-vacuity witness.
