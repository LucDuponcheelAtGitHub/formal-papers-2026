# Convex Modeling of Price Cross-Impact over Time (`arXiv:2609.04712`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, convexity analysis, absence of price manipulation,
index-roll optimization structure, and counterexamples in Vincent Yinjun-Wang and Madeleine Udell,
*Convex Modeling of Price Cross-Impact over Time* (`arXiv:2609.04712`).

## Formalization Notes

The notes below record minor statement clarifications encountered while formalizing
Vincent Yinjun-Wang and Madeleine Udell, *Convex Modeling of Price Cross-Impact over Time*
(`arXiv:2609.04712`).

### 1. Nonnegativity of Impact Scaling Parameters $\ell_i$ (`Section 3.1`, `Introduction.tex:133`)

- **Source statement**: In `Section 3.1` (`Introduction.tex:133`), the single-contract self-impact
  coefficient is defined as $\gamma_{t,i} = \ell_i \frac{\sigma_{t,i}}{v_{t,i}}$ with
  $v_{t,i}, \sigma_{t,i} > 0$ and "where $\ell_i \in \mathbb{R}$ is a learnable parameter."
  Subsequently, `Introduction.tex:142` takes the matrix square root $\mathbf{\Gamma}_t^{1/2}$
  and `Introduction.tex:222` states that $\mathbf{\Lambda}_t \succeq 0$ holds for any
  $\mathbf{\Lambda}_t$ constructed in Section 3.1.
- **Clarification**: If $\ell_i < 0$ (with $v_{t,i}, \sigma_{t,i} > 0$), then $\gamma_{t,i} < 0$, so
  $\mathbf{\Gamma}_t = \mathrm{diag}(\gamma_{t,1}, \dots, \gamma_{t,n})$ has a negative diagonal
  entry and is not positive semidefinite (e.g., for $n = 1$, $\ell_0 = -1$, $v_{0,0} = 1$,
  $\sigma_{0,0} = 1$, $\mathbf{\Gamma}_0 = [-1]$ fails $\mathbf{\Gamma}_0 \succeq 0$). Requiring
  $\ell_i \ge 0$ ensures $\gamma_{t,i} \ge 0$, $\mathbf{\Gamma}_t \succeq 0$, and
  $\mathbf{\Lambda}_t \succeq 0$.
- **Formalization**: `Papers.arxiv_2609_04712.selfImpactMatrix_posSemidef` and
  `Papers.arxiv_2609_04712.transientImpactCost_convex_of_liquidity` assume `∀ i, 0 ≤ ℓ i`.

### 2. Two-Period vs. Three-Period Round Trips in the Asymmetric Causal Model (`Section 3.2` & `Appendix A`, `Introduction.tex:209`, `Appendix.tex:1-21`)

- **Source statement**: `Introduction.tex:209` states that the asymmetric causal matrix
  $G_{ts}\mathbf{\Lambda}_s$ "can make $\mathbf{A}$ indefinite and admit negative-cost round trips,
  i.e., illegal price manipulation. Appendix A gives explicit examples." `Appendix.tex:1-21` then
  presents the $n = 1, T = 2$ matrix
  $$\mathbf{M} = \begin{bmatrix} \gamma_1 & \frac{\rho \gamma_1}{2} \\ \frac{\rho \gamma_1}{2} & \gamma_2 \end{bmatrix}, \qquad \det \mathbf{M} = \gamma_1 \gamma_2 - \frac{\rho^2 \gamma_1^2}{4},$$
  which has $\det \mathbf{M} < 0$ whenever $\gamma_1 > 0$ and $\gamma_2 < \rho^2 \gamma_1 / 4$.
- **Clarification**: The $T = 2$ matrix $\mathbf{M}$ establishes indefiniteness (non-convexity) of
  the quadratic form whenever $\gamma_1 > 0$ and $\gamma_2 < \rho^2 \gamma_1 / 4$ (for example,
  $\mathbf{u} = (-\rho/2, 1)$ gives $\mathbf{u}^\top \mathbf{M} \mathbf{u} = \gamma_2 - \rho^2\gamma_1/4 < 0$).
  For $T = 2$ with $\gamma_1, \gamma_2 > 0$ and $\rho \in (0, 1]$, however, every round trip
  $u_1 + u_2 = 0$ satisfies $\mathbf{u}^\top \mathbf{M} \mathbf{u} = u_1^2(\gamma_1(1 - \rho) + \gamma_2) \ge 0$;
  negative-cost round trips under the asymmetric causal cost $G_{ts}\gamma_s$ arise for $T \ge 3$.
- **Formalization**: `Papers.arxiv_2609_04712.asymmetricCausalTwo_not_posSemidef` and
  `asymmetricCausalTwo_not_convex` formalize the $T = 2$ indefiniteness and non-convexity results of
  Appendix A, while `asymmetricCausalThree_negative_roundTrip` exhibits an explicit $T = 3$
  round trip $\mathbf{u} = (1, -2, 1)$ with strictly negative asymmetric causal cost.

## Source & Attribution

- **Title**: *Convex Modeling of Price Cross-Impact over Time*
- **Author(s)**: Vincent Yinjun-Wang, Madeleine Udell
- **Copyright**: Copyright © 2026 Vincent Yinjun-Wang, Madeleine Udell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.04712 (`arXiv:2609.04712v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero additional axioms and zero `sorry` placeholders:

- **Mathematical scope covered**: Sections 3, 3.1, 3.2, and 3.3 (multi-period holdings dynamics,
  single-period cross-impact matrix $\mathbf{\Lambda}_t = \mathbf{\Gamma}_t^{1/2}\mathbf{C}_t\mathbf{\Gamma}_t^{1/2}$,
  power-law decay kernel $k(h) = (1 + h/\tau)^{-\beta}$, Gamma-mixture representation, Cauchy
  characteristic function positive-semidefiniteness proof, Loewner lower bound
  $\mathbf{A} \succeq \frac{1}{2}\mathrm{diag}(\mathbf{\Lambda}_1, \dots, \mathbf{\Lambda}_T) \succeq 0$,
  convexity of $\phi^{\mathrm{imp}}$, and absence of negative-cost round trips), Section 4.1
  (convexity/concavity of the WTI index-roll optimization problem, logistic volume-share migration,
  empirical $\mathrm{CVaR}_\alpha$, and net PnL), and Appendix A (indefiniteness of the asymmetric
  $2 \times 2$ causal matrix and a 3-period negative-cost round-trip counterexample).
- **Out of scope**: Empirical historical WTI futures data simulations (`Section 4.1`, `Table 1`,
  `Figure 1`).

## Module Structure

- [`Papers/arxiv_2609_04712.lean`](Papers/arxiv_2609_04712/): Barrel module re-exporting the formalization.
- [`Papers/arxiv_2609_04712/SinglePeriod.lean`](Papers/arxiv_2609_04712/SinglePeriod.lean): Cumulative holdings trajectory
  $\mathbf{x}_t = \mathbf{x}_{t-1} + \mathbf{u}_t$, round-trip characterization, single-period
  self-impact $\gamma_{t,i} = \ell_i \sigma_{t,i} / v_{t,i}$, cross-impact matrix
  $\mathbf{\Lambda}_t = \mathbf{\Gamma}_t^{1/2}\mathbf{C}_t\mathbf{\Gamma}_t^{1/2}$, positive
  semidefiniteness, diagonal preservation, and single-period quadratic cost convexity.
- [`Papers/arxiv_2609_04712/TransientKernel.lean`](Papers/arxiv_2609_04712/TransientKernel.lean): Power-law decay kernel
  $k(h) = (1 + h/\tau)^{-\beta}$, Gamma-integral mixture representation, Cauchy characteristic
  function positive-semidefiniteness of exponential kernels, and the Loewner lower bound
  $\mathbf{G} \ge \frac{1}{2}\mathbf{I}_T$ on the symmetrized causal kernel matrix.
- [`Papers/arxiv_2609_04712/ConvexityNoManipulation.lean`](Papers/arxiv_2609_04712/ConvexityNoManipulation.lean):
  Block-Kronecker factorization $\mathbf{A} = \mathbf{B}(\mathbf{G}\otimes\mathbf{I}_n)\mathbf{B}$,
  equivalence $\phi^{\mathrm{imp}}(\mathbf{u}) = \mathbf{u}^\top \mathbf{A} \mathbf{u}$,
  half-cost lower bound $\phi^{\mathrm{imp}}(\mathbf{u}) \ge \frac{1}{2}\sum_{t=1}^T \mathbf{u}_t^\top\mathbf{\Lambda}_t\mathbf{u}_t$,
  convexity of $\phi^{\mathrm{imp}}$, and absence of negative-cost round trips.
- [`Papers/arxiv_2609_04712/IndexRollAndCounterexamples.lean`](Papers/arxiv_2609_04712/IndexRollAndCounterexamples.lean):
  Concavity of the index-roll positioning objective, convexity of its feasible set (round-trip,
  dollar-neutrality, gross notional, and empirical $\mathrm{CVaR}_\alpha$ constraints), logistic
  volume migration monotonicity, and Appendix A counterexamples for the asymmetric causal model.
