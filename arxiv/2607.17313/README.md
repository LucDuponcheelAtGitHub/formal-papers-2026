# Iterated Graph Laplacian for Image Restoration Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Stefano Aleotti, Davide Bianchi, Florian
Boßmann, Marco Donatelli, and Pietro Maurino, *"Iterated graph Laplacian for image restoration
problems"* (`arXiv:2607.17313v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Iterated graph Laplacian for image restoration problems*
- **Authors**: Stefano Aleotti, Davide Bianchi, Florian Boßmann, Marco Donatelli, Pietro Maurino
- **Copyright**: Copyright © 2026 Stefano Aleotti, Davide Bianchi, Florian Boßmann, Marco
  Donatelli, Pietro Maurino (retained under the source license)
- **Source**: <https://arxiv.org/abs/2607.17313> (`arXiv:2607.17313v1`, submitted 2026-07-19,
  updated 2026-07-21, `math.NA`, `cs.NA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this formalization are provided "as-is"
  without warranties or conditions of any kind, whether express or implied (see Section 5 of the
  CC BY 4.0 Legal Code, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2607_17313.lean`,
  `Papers/arxiv_2607_17313/*.lean`, and `README.md`) is an AI-generated adaptation translating the
  definitions, lemmas, propositions, theorems, and proofs of the source preprint into
  machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope & Overview

This formalization covers all analytical and algebraic results in Sections 2–6 and Appendix A of
`arXiv:2607.17313v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Graph Laplacian & Dimension-Free Bounds (Section 2)**: Normalized discrete $\ell^q$ and
  $\ell^\infty$ norms, normalized inner product, Manhattan and toroidal spatial pixel graphs with
  degree bound $d_R \le 2R(R+1)$, contrast-capped Gaussian edge weights, the induced graph
  Laplacian $\Delta_z$ (Definition 1), regularizer $\mathcal{R}_z^q$, and dimension-free operator
  and reference-image Lipschitz bounds (Lemma 1 and Corollary 1).
- **Standing Hypotheses & Single-Step Problem (Section 3)**: Solution set $\mathcal{S}(y)$,
  consistency (Hypothesis 1), uniform joint coercivity (Hypothesis 2) and its squared $q = 2$
  characterization, graph-minimizing solutions $\mathcal{S}_{\mathrm{gm}}(y)$ (Definitions 2–3,
  Remark 1), existence and uniqueness for the fixed-reference problem
  $\Phi_{\alpha,z}^q(\cdot; y)$ (Proposition 1), and sequential stability in data and reference
  image (Corollary 2).
- **Standard Iterative Scheme (Subsection 4.1 & Section 5)**: Existence and uniqueness of the
  standard iterated graph Laplacian sequence (Algorithm 1), finite-iteration stability
  (Theorem 5.1), a priori residual and regularizer bounds, and vanishing-noise convergence to
  $\mathcal{S}_{\mathrm{gm}}(y)$ and $\mathcal{S}(y^{\mathrm{exact}})$ (Theorem 5.2).
- **Error-Equation & Mixed Iterative Schemes (Subsections 4.2–4.3 & Section 6)**: Existence and
  uniqueness of the error-equation scheme (Algorithm 2) and mixed scheme (Algorithm 3), Tikhonov
  error-graph initialization, one-step correction properties (Propositions 2–3),
  finite-iteration stability (Theorem 6.1), and vanishing-noise convergence (Theorems 6.2 and 6.3,
  Remark 2).
- **Joint Coercivity Verification (Appendix A)**:
  - *Finite-dimensional coercivity*: Joint coercivity on connected graphs at fixed discretization.
  - *Subsection A.1 & Proposition 4*: Periodic $n \times n$ toroidal grid Laplacian, 2D
    discrete Fourier transform and Plancherel identity, dimension-free joint coercivity for
    periodic image deblurring with constants independent of $N = n^2$ and $z$, and concrete
    non-degenerate verification on a $4 \times 4$ step-phantom deblurring problem.
  - *Subsection A.2 & Proposition 5*: Continuous Radon polar-coordinate Plancherel identity
    and dimension-free joint coercivity for full-angle computed tomography under the filtered
    backprojection lower bound.

Section 7 consists of numerical experiments (simulated deblurring and computed tomography
reconstructions) and contains no mathematical theorems.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_17313.lean` | Umbrella | Public module importing all 9 formalization modules |
| `Papers/arxiv_2607_17313/DiscreteNorms.lean` | Section 2 | Normalized $\ell^q$/$\ell^\infty$ norms, inner product, box bounds, Manhattan & toroidal pixel graphs ($d_R \le 2R(R+1)$) |
| `Papers/arxiv_2607_17313/GraphLaplacian.lean` | Section 2 | Graph Laplacian (`WeightedGraph.formalLaplacian` bridge, Definition 1), discrete Green identities, Gaussian weights, $\Delta_z$, and $\mathcal{R}_z^q$ |
| `Papers/arxiv_2607_17313/GraphEstimates.lean` | Subsection 2.1 | Dimension-free bounds and reference-image Lipschitz estimates for $\Delta_z$ and $\mathcal{R}_z^q$ (Lemma 1, Corollary 1) |
| `Papers/arxiv_2607_17313/Hypotheses.lean` | Section 3 | Solution set $\mathcal{S}(y)$, consistency (Hypothesis 1), uniform joint coercivity (Hypothesis 2), $\mathcal{S}_{\mathrm{gm}}(y)$ (Definitions 2–3, Remark 1) |
| `Papers/arxiv_2607_17313/SingleStep.lean` | Subsection 3.1 | Single-step variational functional $\Phi_{\alpha,z}^q(\cdot; y)$, well-posedness (Proposition 1), sequential stability (Corollary 2) |
| `Papers/arxiv_2607_17313/StandardScheme.lean` | Subsection 4.1, Section 5 | Standard iterative scheme (Algorithm 1), finite-iteration stability (Theorem 5.1), a priori estimates, vanishing-noise convergence (Theorem 5.2) |
| `Papers/arxiv_2607_17313/ErrorMixedSchemes.lean` | Subsections 4.2–4.3, Section 6 | Error-equation (Algorithm 2) & mixed (Algorithm 3) schemes, Tikhonov initialization, Propositions 2–3, Theorems 6.1–6.2, Remark 2, Theorem 6.3 |
| `Papers/arxiv_2607_17313/JointCoercivity.lean` | Appendix A (Subsection A.2) | Connected-graph joint coercivity, Radon polar Plancherel identity, full-angle CT joint coercivity (Proposition 5) |
| `Papers/arxiv_2607_17313/PeriodicDeblurring.lean` | Appendix A (Subsection A.1) | Periodic 2D grid Laplacian, 2D DFT, dimension-free periodic deblurring coercivity (Proposition 4), $4 \times 4$ intended-domain witnesses |
